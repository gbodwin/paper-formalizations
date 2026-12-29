import Spanning.BlockSeeds

namespace Spanning.Lower.Trial
open Finset
variable {n b m p q k : ℕ} {X Y : Type} (D : Trial n b m X Y) (s : Scheme n p q)

theorem budget_gap (sparse : 12*k ≤ b*m) (few : 48*p ≤ b) (x : X)
    (base_ok : 2*s.coins.card ≤ 3*(wins s (D.base x) k false).card)
    (planted_ok : ∀ z, 2*s.coins.card ≤ 3*(wins s (D.plant x z) k false).card) :
    s.coins.card*(b*m) + 6*(∑ w ∈ s.coins, D.baseline s x w) ≤
      6*(∑ w ∈ s.coins, D.challenge s x w) := by
  have a := D.ordinary_total s x base_ok
  have h := D.planted_total s x planted_ok
  have u := Nat.mul_le_mul_left s.coins.card sparse
  have v := Nat.mul_le_mul_left s.coins.card (Nat.mul_le_mul_right m few)
  linarith

/-- If preprocessing touches few blocks and the size bound is small,
some fixed tape yields a local distinguishing gap of at least 1/6.
The query tree depends on outside data and the two requested vertices.
Success on the inputs alone is used, including for connected trials. -/
theorem distinguish (sparse : 12*k ≤ b*m) (few : 48*p ≤ b)
    (worlds : Finset X)
    (base_ok : ∀ x ∈ worlds, 2*s.coins.card ≤ 3*(wins s (D.base x) k false).card)
    (planted_ok : ∀ x ∈ worlds, ∀ z,
      2*s.coins.card ≤ 3*(wins s (D.plant x z) k false).card) :
    ∃ Q : Fin b → Y → ReaderTree n q,
      worlds.card*(b*m) + 6*(∑ x ∈ worlds, (D.ordinary Q x).card) ≤
        6*(∑ x ∈ worlds, (D.planted Q x).card) := by
  have g := sum_le_sum (s := worlds)
    (fun x h => D.budget_gap s sparse few x (base_ok x h) (planted_ok x h))
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,← mul_sum,← mul_sum] at g
  have u : (∑ w ∈ s.coins, (worlds.card*(b*m)+6*(∑ x ∈ worlds, D.baseline s x w))) ≤
      ∑ w ∈ s.coins, 6*(∑ x ∈ worlds, D.challenge s x w) := by
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,← mul_sum,← mul_sum,
      sum_comm (s := s.coins) (t := worlds),sum_comm (s := s.coins) (t := worlds)]
    rwa [mul_left_comm s.coins.card]
  by_contra h
  apply (not_lt_of_ge u)
  apply sum_lt_sum_of_nonempty s.live
  intro w _
  exact lt_of_not_ge (fun e => h ⟨D.localReader (s.program w),e⟩)

end Spanning.Lower.Trial
