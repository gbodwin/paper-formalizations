import LocalError.Packing

namespace LocalError.Network
open SimpleGraph Finset
variable {V : Type} [DecidableEq V] [Fintype V] {N : Network V} {T H : Finset (Sym2 V)}
  {s t : V} {r W α : ℝ}

def UnitTree (N : Network V) (T : Finset (Sym2 V)) : Prop :=
  N.Connected T ∧ ∀ e ∈ T, N.w e ≤ 1

omit [Fintype V] [DecidableEq V] in
private theorem closed (p : N.G.Walk s t) (hp : Uses T p) (S : Finset V) (hs : s ∈ S)
    (h : ∀ x ∈ S, ∀ y, N.G.Adj x y → s(x,y) ∈ T → y ∈ S) : t ∈ S := by
  induction p with
  | nil => exact hs
  | cons a p ih =>
    exact ih (fun e he => hp e (by simp [he])) (h _ hs _ a (hp _ (by simp)))

omit [DecidableEq V] in
theorem ball_count (ht : N.UnitTree T) (s : V) (hr : r ≤ Fintype.card V) :
    r ≤ ((N.ball T s r).card : ℝ) := by
  classical
  have by_step (k : ℕ) (hk : k < Fintype.card V) : k+1 ≤ (N.ball T s k).card := by
    induction k with
    | zero =>
      exact card_pos.mpr ⟨s,mem_ball.mpr (by simpa using (refl (N := N) (H := T) s))⟩
    | succ k ih =>
      let A := N.ball T s k
      let B := N.ball T s (↑(k+1 : ℕ))
      have inc : A ⊆ B := fun _ h => mem_ball.mpr ((mem_ball.mp h).weaken (by simp))
      by_cases eq : A = B
      · have all (v : V) : v ∈ A := by
          obtain ⟨p,hp⟩ := ht.1 s v
          apply closed p hp A (mem_ball.mpr ((refl _).weaken (by positivity)))
          intro x hx y a e
          rw [eq]
          exact mem_ball.mpr (((mem_ball.mp hx).trans (step a e)).weaken (by
            rw [Nat.cast_succ]; exact add_le_add le_rfl (ht.2 _ e)))
        have sub : (univ : Finset V) ⊆ B := fun v _ => inc (all v)
        exact hk.trans_le (by simpa [B] using card_le_card sub)
      · exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt
          (card_lt_card ⟨inc,fun b => eq (Subset.antisymm inc b)⟩))
  by_cases h : 0 ≤ r
  · by_cases hz : ⌈r⌉₊ = 0
    · have e := Nat.le_ceil r
      rw [hz,Nat.cast_zero] at e
      exact e.trans (by positivity)
    let k := ⌈r⌉₊ - 1
    have hceil : k+1 = ⌈r⌉₊ := by unfold k; omega
    have hk : k < Fintype.card V := by
      have := Nat.ceil_le.mpr hr
      omega
    have hkr : (k:ℝ) ≤ r := by
      have := Nat.ceil_lt_add_one h
      rw [← hceil,Nat.cast_succ] at this
      linarith
    have sub : N.ball T s k ⊆ N.ball T s r := fun _ hx =>
      mem_ball.mpr ((mem_ball.mp hx).weaken hkr)
    apply (Nat.le_ceil r).trans
    rw [← hceil]
    exact Nat.cast_le.mpr ((by_step k hk).trans (card_le_card sub))
  exact (le_of_not_ge h).trans (by positivity)

end LocalError.Network
