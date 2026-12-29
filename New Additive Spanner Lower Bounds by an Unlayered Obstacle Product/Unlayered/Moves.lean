import Unlayered.Inner

/-! Cutting an actual simple graph walk at the input ports. The final
endpoint of each piece is stored at the start of the next piece or at t. -/
namespace Unlayered.Moves
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {s t : V} {I : V → Prop}

def IsMove (I : V → Prop) (p : G.Walk s t) : Prop :=
  I s ∧ I t ∧ 0 < p.length ∧ ∀ x ∈ p.support.dropLast.tail, ¬I x

inductive Cut (I : V → Prop) : {s t : V} → G.Walk s t → List (List V) → Prop where
  | stop {s : V} (hs : I s) : Cut I (.nil : G.Walk s s) []
  | step {s t u : V} {p : G.Walk s u} {q : G.Walk u t} {L : List (List V)}
      (hp : IsMove I p) (hq : Cut I q L) : Cut I (p.append q) (p.support.dropLast :: L)

theorem first (p : G.Walk s t) (ht : I t) :
    ∃ u, I u ∧ ∃ (a : G.Walk s u) (b : G.Walk u t),
      a.append b = p ∧ ∀ x ∈ a.support.dropLast, ¬ I x := by
  induction p with
  | nil => exact ⟨_,ht,.nil,.nil,rfl,by simp⟩
  | @cons s v t e p ih =>
    by_cases hs : I s
    · exact ⟨_,hs,.nil,.cons e p,rfl,by simp⟩
    obtain ⟨u,hu,a,b,he,ha⟩ := ih ht
    refine ⟨u,hu,.cons e a,b,by rw [Walk.cons_append,he],?_⟩
    rw [Walk.support_cons,List.dropLast_cons_of_ne_nil a.support_ne_nil]
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact hs
    · exact ha x hx

theorem cuts {s : V} (p : G.Walk s t) (hs : I s) (ht : I t) :
    ∃ L, Cut I p L := by
  cases p with
  | nil => exact ⟨_,.stop hs⟩
  | cons e p =>
    obtain ⟨u,hu,a,b,he,ha⟩ := first p ht
    have hlt : b.length < (Walk.cons e p).length := by
      rw [← he, Walk.length_cons, Walk.length_append]
      omega
    obtain ⟨L,hL⟩ := cuts b hu ht
    rw [← he,← Walk.cons_append]
    refine ⟨_,.step ⟨hs,hu,by simp,?_⟩ hL⟩
    rw [Walk.support_cons,List.dropLast_cons_of_ne_nil a.support_ne_nil]
    exact ha
termination_by p.length

theorem flatten {p : G.Walk s t} {L} (h : Cut I p L) :
    p.support = L.flatten ++ [t] := by
  induction h with
  | stop => rfl
  | step _ _ ih =>
    rw [Walk.support_append_eq_support_dropLast_append,ih,List.flatten_cons,List.append_assoc]

/-- Proposition 1. The half-open vertex lists are pairwise disjoint. -/
theorem decompose (p : G.Walk s t) (hs : I s) (ht : I t) (hp : p.IsPath) :
    ∃ L, Cut I p L ∧ L.Pairwise List.Disjoint ∧
      (∀ l ∈ L, l.Nodup) ∧ p.support = L.flatten ++ [t] := by
  obtain ⟨L,hL⟩ := cuts p hs ht
  have h := hp.support_nodup
  rw [flatten hL,List.nodup_append,List.nodup_flatten] at h
  exact ⟨L,hL,h.1.2,h.1.1,flatten hL⟩

end Unlayered.Moves
