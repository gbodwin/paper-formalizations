import Spanning.StageAxis

namespace Spanning.Stage
open Multi Color Scan Finset

open Classical in
def rare {X : Type} [Fintype X] (q : ℕ) (P : X → Prop) :=
  q*(univ.filter fun x => ¬P x).card ≤ Fintype.card X

open Classical in
theorem event_bound {J : Type} [Fintype J] [DecidableEq J] {X : J → Type}
    [∀ i, Fintype (X i)] (P : ∀ i, X i → Prop) {n : ℕ} (hn : 2 ≤ n)
    (small : Fintype.card J ≤ Nat.clog 2 n+1)
    (bound : ∀ i, n^94*(univ.filter fun x => ¬P i x).card ≤ Fintype.card (X i)) :
    rare (n^92) (fun x : ∀ i, X i => ∀ i, P i (x i)) := by
  unfold rare
  have h : Fintype.card J ≤ n^2 := by
    have u : Nat.clog 2 n ≤ n := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
      Nat.lt_two_pow_self.le
    rw [pow_two]
    exact small.trans (le_trans (by omega : Nat.clog 2 n+1 ≤ 2*n) (Nat.mul_le_mul_right _ hn))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n^2 from Nat.pow_pos (by omega))
  rw [← mul_assoc,← pow_add,show (2:ℕ)+92 = 94 by rfl]
  apply le_trans _ ((same_time P bound).trans (Nat.mul_le_mul_right _ h))
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro f hf
  simp only [mem_filter] at hf ⊢
  exact hf

theorem rare.weaken {X : Type} [Fintype X] {q : ℕ} {P Q : X → Prop}
    (h : rare q P) (imp : ∀ x, P x → Q x) : rare q Q := by
  classical
  unfold rare at *
  apply le_trans _ h
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro x hx
  obtain ⟨leg,no⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨leg,fun p => no (imp x p)⟩

theorem all_layers {n : ℕ} (I : Input n) (hn : 2 ≤ n) (m : Mode) (r : ℕ) :
    rare (n^92) (Success I hn m r) := by
  refine event_bound (J := Indices I m) (X := fun i => SeedAt I (levelAt I m i) r (rounds n))
    (fun i => Obtained I m (scale_pos hn i) r (rounds n)) hn
    (axis_count I.graph (base m n)) ?_
  intro i
  exact finite_layer hn I m (scale_pos hn i) (bounded i) r

end Spanning.Stage
