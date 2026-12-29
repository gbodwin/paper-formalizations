import PathDiscrepancy.LayersValid
import PathDiscrepancy.Refine

/-! Relaxation with materialized layers. One table lists one answer per
source for a fixed destination. Paths containing repeated vertices are
permitted while processing a layer. -/
namespace PathDiscrepancy.Search
open Ordered
variable {V R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [DecidableEq V]
variable {a : V → V → Prop} [DecidableRel a] {s t : V} {p : List V}
variable {L : List V}

def solve (a : V → V → Prop) [DecidableRel a] (w : V → V → R) (L : List V)
    (h : ℕ) (s t : V) := advance a w t (layer a w L t h) s

theorem compete (all : ∀ v, v ∈ L) (w : V → V → R) (hp : route a s t p)
    (h : ℕ) (size : p.length ≤ h+1) :
    solve a w L h s t ≠ [] ∧ cost w (solve a w L h s t) ≤ cost w p := by
  induction p using List.twoStepInduction generalizing s h with
  | nil => simp [route] at hp
  | singleton x =>
    have e : x = s := Option.some.inj hp.1
    have f : x = t := Option.some.inj hp.2.1
    subst s t
    exact dominates w (List.mem_cons.mpr (.inl (by simp))) (List.cons_ne_nil _ _)
  | cons_cons x y b _ ih =>
    have e : x = s := Option.some.inj hp.1
    subst s
    cases h with
    | zero => simp at size
    | succ h =>
      have rest : route a y t (y::b) :=
        ⟨rfl,by simpa using hp.2.1,(List.isChain_cons_cons.mp hp.2.2).2⟩
      obtain ⟨ne,le⟩ := ih y rest h (Nat.le_of_succ_le_succ size)
      have live := (advance_valid w (layer_valid a w L t h) (s := y) ne).2
      have mem : solve a w L h y t ∈ layer a w L t (h+1) :=
        List.mem_map.mpr ⟨y,all y,rfl⟩
      obtain ⟨ys,eq⟩ := List.head?_eq_some_iff.mp (show (solve a w L h y t).head? = some y from live.1)
      rw [eq] at mem le
      have hit : x::y::ys ∈ choices a x t (layer a w L t (h+1)) :=
        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,mem,
          by simp [offer,(List.isChain_cons_cons.mp hp.2.2).1]⟩)
      obtain ⟨z,d⟩ := dominates w hit (List.cons_ne_nil _ _)
      exact ⟨z,d.trans (add_le_add_right le (w x y))⟩

theorem recover [Fintype V] (all : ∀ v, v ∈ L) {w : V → V → R}
    (h : Geodesic a w p) (src : p.head? = some s) (dst : p.getLast? = some t) :
    solve a w L (Fintype.card V) s t = p := by
  obtain ⟨ne,le⟩ := compete all w ⟨src,dst,h.chain⟩ (Fintype.card V)
    (Nat.le_succ_of_le (length_bound h.simple))
  have live := (advance_valid w (layer_valid a w L t (Fintype.card V)) (s := s) ne).2
  by_contra diff
  exact (h.strict _ _ src dst _ live diff).not_ge le

end PathDiscrepancy.Search
