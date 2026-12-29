import Spanning.BlockTrial
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Spanning.Lower.Trial
open Finset
variable {n b m p q k : ℕ} {X Y : Type} (D : Trial n b m X Y) (s : Scheme n p q)

def baseline (x : X) (w : s.Seed) := (D.ordinary (D.localReader (s.program w)) x).card

def challenge (x : X) (w : s.Seed) := (D.planted (D.localReader (s.program w)) x).card

theorem ordinary_total (x : X)
    (ok : 2*s.coins.card ≤ 3*(wins s (D.base x) k false).card) :
    3*(∑ w ∈ s.coins, D.baseline s x w) ≤
      3*(s.coins.card*(k+2*p*m))+s.coins.card*(b*m) := by
  classical
  let bad := fun w => ¬ Correct (D.base x) (s.program w) k false
  have a : 3*(s.coins.filter bad).card ≤ s.coins.card := by
    have eq := card_filter_add_card_filter_not (s := s.coins)
      (fun w => Correct (D.base x) (s.program w) k false)
    unfold bad
    unfold wins at ok
    omega
  have each (w : s.Seed) :
      D.baseline s x w ≤ k+2*p*m + if bad w then b*m else 0 := by
    split
    · have h : D.baseline s x w ≤ b*m := by
        simpa only [baseline,Test,Fintype.card_prod,Fintype.card_fin] using
          (card_le_univ (D.ordinary (D.localReader (s.program w)) x))
      omega
    · rename_i h
      exact D.sparse _ x (not_not.mp h)
  have bound := sum_le_sum (s := s.coins) (fun w _ => each w)
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
      Nat.cast_id,Nat.cast_id] at bound
  apply (Nat.mul_le_mul_left 3 bound).trans
  rw [Nat.mul_add,← Nat.mul_assoc 3 (s.coins.filter bad).card]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ a) _

theorem planted_total (x : X)
    (ok : ∀ z, 2*s.coins.card ≤ 3*(wins s (D.plant x z) k false).card) :
    b*m*(2*s.coins.card) ≤
      3*((∑ w ∈ s.coins, D.challenge s x w)+s.coins.card*(2*p*m)) := by
  classical
  let W (w : s.Seed) (z : Test b m) :=
    Correct (D.plant x z) (s.program w) k false
  have each (w : s.Seed) : (univ.filter (W w)).card ≤ D.challenge s x w + 2*p*m := by
    have sub : univ.filter (W w) ⊆ D.planted (D.localReader (s.program w)) x ∪
        D.hits (s.program w) x :=
      fun z hz => D.forced _ x z ((mem_filter.mp hz).2)
    exact (card_le_card sub).trans ((card_union_le ..).trans
      (Nat.add_le_add_left (D.hit_budget _ x) _))
  have swap : (∑ z, (wins s (D.plant x z) k false).card) =
      ∑ w ∈ s.coins, (univ.filter (W w)).card := by
    simp only [wins,filter_sum,W]
    rw [sum_comm]
  have u := sum_le_sum (s := (univ : Finset (Test b m))) (fun z _ => ok z)
  rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_id,← mul_sum,swap] at u
  apply u.trans
  apply Nat.mul_le_mul_left
  simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id] using
    sum_le_sum (s := s.coins) (fun w _ => each w)

end Spanning.Lower.Trial
