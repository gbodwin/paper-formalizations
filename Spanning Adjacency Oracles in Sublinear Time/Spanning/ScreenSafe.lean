import Spanning.ScreenCal

namespace Spanning.Screen
open Scan Finset
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {n : ℕ} {T D : K}

def Safe (D T : K) (y : Bool) := (y = false → D ≤ T) ∧ (y = true → T ≤ 1024*D)
abbrev reps (n : ℕ) := 100*Nat.clog 2 n
variable [FloorSemiring K]
abbrev Tape (n : ℕ) (T : K) := Sample n (batch n T) (reps n)

open Classical in
theorem mistakes (I : Input n) (hn : 2 ≤ n) (tp : 0 < T) (tn : T ≤ n)
    (avg : (volume I.graph:K) = n*D) :
    n^92*(univ.filter fun x : Tape n T => ¬ Safe D T (screen (hits I) x)).card ≤
      Fintype.card (Tape n T) := by
  have k : n^92 ≤ 2^reps n := by
    unfold reps
    rw [mul_comm, pow_mul]
    exact (Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 92 ≤ 100)).trans
      (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) n) _)
  apply le_trans (Nat.mul_le_mul_right _ k)
  by_cases h : D ≤ T
  · by_cases a : T ≤ 1024*D
    · have e (x : Tape n T) : Safe D T (screen (hits I) x) :=
        ⟨fun _ => h,fun _ => a⟩
      simp [e]
    have u : 0 < Fintype.card (Pair n) :=
      lt_of_lt_of_le (Nat.pow_pos (by omega)) (pair_count hn).1
    apply le_trans _ (infrequent (hits I) u
      (small_count I hn tp tn avg (le_of_not_ge a)) (reps n))
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,fun e =>
      (mem_filter.mp hx).2 ⟨fun _ => h,fun b => by simp [e] at b⟩⟩
  · have a : T ≤ 1024*D := by linarith
    apply le_trans _ (frequent (hits I) (calibration hn tp tn).1
      (big_count I hn tp tn avg (le_of_not_ge h)) (reps n))
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,fun e =>
      (mem_filter.mp hx).2 ⟨fun b => by simp [e] at b,fun _ => a⟩⟩

open Classical in
theorem two_events {A B : Type} [Fintype A] [Fintype B] (hn : 2 ≤ n)
    (P : A → Prop) (Q : B → Prop)
    (h : n^92*(univ.filter fun a => ¬P a).card ≤ Fintype.card A)
    (g : n^92*(univ.filter fun b => ¬Q b).card ≤ Fintype.card B) :
    n^91*(univ.filter fun z : A × B => ¬(P z.1 ∧ Q z.2)).card ≤ Fintype.card (A × B) := by
  let X := (univ.filter fun a => ¬P a) ×ˢ (univ : Finset B)
  let Y := (univ : Finset A) ×ˢ (univ.filter fun b => ¬Q b)
  have sub : (univ.filter fun z : A × B => ¬(P z.1 ∧ Q z.2)) ⊆ X ∪ Y := by
    intro z hz
    by_cases a : P z.1
    · exact mem_union.mpr (.inr (mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,
        fun b => (mem_filter.mp hz).2 ⟨a,b⟩⟩⟩))
    · exact mem_union.mpr (.inl (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,a⟩,mem_univ _⟩))
  apply le_trans (Nat.mul_le_mul_left _ ((card_le_card sub).trans (card_union_le X Y)))
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < n)
  rw [← mul_assoc,← pow_succ',show (91:ℕ)+1=92 by rfl,Fintype.card_prod]
  unfold X Y
  rw [card_product,card_product,card_univ,card_univ]
  linarith only [Nat.mul_le_mul_right (Fintype.card B) h,Nat.mul_le_mul_left (Fintype.card A) g,
    Nat.mul_le_mul_right (Fintype.card A*Fintype.card B) hn]

end Spanning.Screen
