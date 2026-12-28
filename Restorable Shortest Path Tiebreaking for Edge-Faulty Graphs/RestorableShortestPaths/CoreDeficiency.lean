import RestorableShortestPaths.CoreScaleLift

/-!
# Expected attachment cost without logarithms

A vertex of degree t publishes its entire list exactly if it sees too
few centers. Apply the lower tail at floor(t/((f+1)d)). Multiplication
by t costs at most another factor (f+1)d, since j+1 ≤ 2^j.
All expectations in this module are finite sums with cleared denominators.
-/

namespace RestorableShortestPaths.Distributed.Additive

open Truncated Sample Cluster Local

variable {n d b c f : Nat} {G : Graph (Fin n)} {P : Neighbors n}

def charge (N C : Finset (Fin n)) (f : Nat) : Nat :=
  if (N ∩ C).card ≤ f then N.card else 0

noncomputable def extraCost (G : Graph (Fin n)) (C : Finset (Fin n)) (f : Nat) :=
  ∑ x, charge (neighbors G x) C f

theorem avg_charge (N : Finset (Fin n)) (hd : 2 ≤ d) (f : Nat) :
    (∑ a : Mask n d, charge N (centers a) f) ≤ (f+1)^2 * d * d^n := by
  let t := (f+1)*d
  let j := N.card/t
  have ht : 0 < t := Nat.mul_pos (Nat.succ_pos _) (by omega)
  have hl : (f+1)*(d*j) ≤ N.card := by
    rw [← Nat.mul_assoc,Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  have hu : N.card ≤ 2^j*t := by
    calc
      _ ≤ j*t+t := (Nat.lt_div_mul_add ht).le
      _ = (j+1)*t := (Nat.succ_mul ..).symm
      _ ≤ _ := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
  have he : (∑ a : Mask n d, charge N (centers a) f) = (deficient d f N).card * N.card := by
    rw [deficient,Finset.card_filter,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun a _ => by unfold charge;split <;> simp_all)
  rw [he]
  calc
    _ ≤ (deficient d f N).card*(2^j*t) := Nat.mul_le_mul_left _ hu
    _ = (deficient d f N).card*2^j*t := (Nat.mul_assoc ..).symm
    _ ≤ ((f+1)*d^n)*t := Nat.mul_le_mul_right _ (deficient_tail hd hl)
    _ = _ := by unfold t;ring

theorem avg_extraCost (G : Graph (Fin n)) (hd : 2 ≤ d) (f : Nat) :
    (∑ a : Mask n d, extraCost G (centers a) f) ≤
      n * ((f+1)^2 * d) * Fintype.card (Mask n d) := by
  unfold extraCost
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _x : Fin n, (f+1)^2 * d * d^n :=
      Finset.sum_le_sum (fun _ _ => avg_charge _ hd _)
    _ = _ := by simp [Sample.Mask,Nat.mul_assoc]

theorem attach_charge (hp : Input G P) (C : Finset (Fin n)) (f : Nat) :
    (arcs P C f).card ≤ n*C.card + extraCost G C f := by
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ x, (C.card + charge (neighbors G x) C f) := by
      apply Finset.sum_le_sum
      intro x _
      apply Finset.card_image_le.trans
      rw [attach_eq hp,charge]
      split
      · exact Nat.le_add_left ..
      · exact (Finset.card_le_card Finset.inter_subset_right).trans (Nat.le_add_right ..)
    _ = _ := by simp [Finset.sum_add_distrib,extraCost]

theorem avg_other {α : Type} [Fintype α] (G : Graph (Fin n)) (hn : 2 ≤ n)
    (b f : Nat) :
    (∑ z : Coin n b × α, extraCost G (centers z.1) f) ≤
      (2*(f+1)^2 * (scale n b)^b * n) * Fintype.card (Coin n b × α) := by
  obtain ⟨hd,_,hu⟩ := rate_bound hn b
  have hh := avg_extraCost G hd f
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,Fintype.card_prod]
  apply (Nat.mul_le_mul_left _ hh).trans
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hu)))).trans
  exact le_of_eq (by ring)

theorem universal_edges (H : Graph (Fin n)) : (edges H).card ≤ n*n := by
  classical
  unfold edges
  apply Finset.card_image_le.trans
  apply (Finset.card_le_card (Finset.filter_subset ..)).trans
  simp [Arc]

end RestorableShortestPaths.Distributed.Additive
