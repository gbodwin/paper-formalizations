import PathDiscrepancy.TableRMS

namespace PathDiscrepancy.Leaves
open Finset Grid
variable {V X : Type*} [Fintype V] [Fintype X] [DecidableEq V] [DecidableEq X]

theorem amortize {n N M S B : ℕ} (pos : 0 < B) (large : 256*B ≤ n) (size : N ≤ 2*n)
    (hard : n*(n^2)^2 ≤ B*M^2) (cost : M ≤ 2*S + 8*n^2) :
    N*(N^2)^2 ≤ 512*B*S^2 := by
  have le : 16*n^2 ≤ M := by
    by_contra! no
    apply (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left no (by decide : 2 ≠ 0)) pos).not_ge
    calc
      _ = 256*B*(n^2)^2 := by ring
      _ ≤ _ := (Nat.mul_le_mul_right _ large).trans hard
  have bound : M ≤ 4*S := by omega
  calc
    _ ≤ 2*n*((2*n)^2)^2 := Nat.mul_le_mul size
      (Nat.pow_le_pow_left (Nat.pow_le_pow_left size _) _)
    _ = 32*(n*(n^2)^2) := by ring
    _ ≤ 32*(B*(4*S)^2) := Nat.mul_le_mul_left _ (hard.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _)))
    _ = _ := by ring

theorem room {k : ℕ} (hk : 512 ≤ k) : 0 < rmsLoss k ∧ 256*rmsLoss k ≤ 2^k := by
  constructor
  · unfold rmsLoss
    exact Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
  have a := (Dyadic.large (show 32 ≤ k/8 by omega)).1
  unfold Grid.Dyadic.layers at a
  have b : k ≤ 2^(k/8) := by omega
  unfold rmsLoss
  rw [← mul_assoc]
  calc
    _ ≤ 2^256 * (2^(k/8))^4 :=
      Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left b 4)
    _ = 2^(256+k/8*4) := by rw [← pow_mul,← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem energy {T : V → V → List V} {Q : X → X → List X} {f : V → X}
    (inj : Function.Injective f) (Y : Finset V) (c : X → Bool) (z : V → Bool)
    (bound : ∀ x y, (linearAnswer Y (T x y).toFinset z).natAbs ≤
      (linearAnswer univ (Q (f x) (f y)).toFinset c).natAbs + 2) :
    RMS.squares (univ : Finset (V × V)) (fun e => (T e.1 e.2).toFinset) Y z ≤
      2*RMS.squares (univ : Finset (X × X)) (fun e => (Q e.1 e.2).toFinset) univ c +
        8*(Fintype.card V)^2 := by
  let g : V × V → X × X := fun e => (f e.1,f e.2)
  let m : X × X → ℕ := fun e => (linearAnswer univ (Q e.1 e.2).toFinset c).natAbs
  have one : Function.Injective g := fun _ _ e => Prod.ext (inj (congrArg Prod.fst e))
    (inj (congrArg Prod.snd e))
  have sum : (∑ e, (m (g e))^2) ≤ ∑ e, (m e)^2 := by
    have h := sum_le_sum_of_subset_of_nonneg (subset_univ (univ.image g))
      (f := fun e => m e ^ 2) (by intros; omega)
    rwa [sum_image one.injOn] at h
  have count : (∑ _ : V × V, 8 : ℕ) = 8*(Fintype.card V)^2 := by
    simp [Fintype.card_prod,pow_two,mul_comm]
  unfold RMS.squares
  apply le_trans _ (Nat.add_le_add (Nat.mul_le_mul_left 2 sum) count.le)
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  apply (Nat.pow_le_pow_left (bound i.1 i.2) 2).trans
  change (m (g i)+2)^2 ≤ 2*m (g i)^2 + 8
  have t := sq_nonneg ((m (g i) : ℤ)-2)
  exact_mod_cast (by nlinarith : ((m (g i):ℤ)+2)^2 ≤ 2*(m (g i):ℤ)^2 + 8)

end PathDiscrepancy.Leaves
