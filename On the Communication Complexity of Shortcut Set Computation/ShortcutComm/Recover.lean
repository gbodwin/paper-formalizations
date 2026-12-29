import ShortcutComm.Capped
import ShortcutComm.Cover
import Mathlib.Tactic.Ring

/-! B.3.1. Recover exactly K vertices by following a maximizing neighbor
for K−1 rounds. Isolated deleted vertices cannot start these paths if K ≥ 2. -/

namespace ShortcutComm.Capped
open Labels Protocol
noncomputable section

variable {V : Type} [DecidableEq V] [Fintype V] {x : V} {K : ℕ}
  {l : Lab V} {A B G : Graph V}

theorem count_iff (hl : Fixed G ∅ K l) (hg : DAG G) (x : V) {k : ℕ} (hk : k ≤ K) :
    k ≤ l x ↔ ∃ xs, Route G x xs ∧ k ≤ (x :: xs).length := by
  simpa [fresh] using hl.threshold hg x hk

theorem take_spec (hl : Fixed (A ⊔ B) ∅ K l) (k : ℕ) (h : k+1 ≤ l x) :
    let p := follow l k x
    Route (A ⊔ B) x (p.out A B) ∧ (p.out A B).length = k ∧ p.cost A B = k * voteBits V := by
  induction k generalizing x with
  | zero => exact ⟨.stop _,rfl,by simp [follow]⟩
  | succ k ih =>
    obtain ⟨ho,hc⟩ := vote_spec A B l x
    have hx := hl.eq x
    simp only [point,Finset.notMem_empty,↓reduceIte] at hx
    simp only [follow,out_bind,cost_bind,hc]
    cases he : (vote l x).out A B with
    | none =>
      rw [he] at ho
      have hz : best (A ⊔ B) l x ≤ 0 :=
        Finset.sup_le fun u hu => False.elim (ho u (mem_succs.mp hu))
      omega
    | some y =>
      rw [he] at ho
      have hm : best (A ⊔ B) l x ≤ l y :=
        Finset.sup_le fun u hu => ho.2 u (mem_succs.mp hu)
      obtain ⟨hp,hs,hb⟩ := ih (x := y) (by omega)
      simp only [out_map,cost_map,List.length_cons,hs,hb,Nat.succ_mul k]
      exact ⟨.step ho.1 hp,True.intro,Nat.add_comm _ _⟩

open Classical in
def find (V : Type) [Fintype V] [DecidableEq V] (K : ℕ) :
    Protocol (Graph V) (Graph V) (List V) :=
  (capped V K).bind fun t =>
    if h : ∃ x, K ≤ t x then
      (follow t (K-1) h.choose).map (List.cons h.choose)
    else done []

def Answer (G : Graph V) (K : ℕ) (p : List V) : Prop :=
  (p = [] ∧ Short G (K - 1)) ∨ (∃ x xs, p = x :: xs ∧ Route G x xs ∧ p.length = K)

theorem find_spec (hk : 1 ≤ K) (hn : K ≤ Fintype.card V) (hg : DAG (A ⊔ B)) :
    Answer (A ⊔ B) K ((find V K).out A B) ∧
    (find V K).cost A B ≤ 10 * Fintype.card V * Nat.clog 2 (Fintype.card V + 1) := by
  classical
  obtain ⟨hl, hc⟩ := capped_spec hk hg
  have hcost : (capped V K).cost A B + (K-1) * voteBits V ≤
      10 * Fintype.card V * Nat.clog 2 (Fintype.card V + 1) := by
    apply le_trans (Nat.add_le_add (le_trans hc (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left 2 (wordBits_le hn)))) (Nat.mul_le_mul_right _ (le_trans
        (Nat.sub_le K 1) hn)))
    unfold voteBits
    exact le_of_eq (by ring)
  simp only [find,out_bind,cost_bind]
  split
  · rename_i h
    obtain ⟨hp,hs,hb⟩ := take_spec (x := h.choose) hl (K-1) (by have := h.choose_spec; omega)
    simp only [out_map,cost_map,hb]
    exact ⟨.inr ⟨_,_,rfl,hp,by rw [List.length_cons,hs]; omega⟩,hcost⟩
  · rename_i h
    refine ⟨.inl ⟨rfl,?_⟩,le_trans (Nat.add_le_add_left (Nat.zero_le _) _) hcost⟩
    intro x xs p
    have hn' : ¬ K ≤ (x :: xs).length :=
      fun hy => h ⟨x,(count_iff hl hg x le_rfl).mpr ⟨xs,p,hy⟩⟩
    omega

end
end ShortcutComm.Capped
