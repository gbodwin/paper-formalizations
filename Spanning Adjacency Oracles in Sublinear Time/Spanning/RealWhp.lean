import Spanning.RealRun

namespace Spanning.Price
open Regular Finset Shuffle
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]
  {n : ℕ} {I : Input n} {D C r : K}

open Classical in
theorem tail_of_indicator {X : Type} [Fintype X] [Nonempty X] {q : ℕ} (pos : 0 < q)
    (P : X → Prop) (g : X → ℚ) (good : ∀ x, (if P x then (0:ℚ) else 1) ≤ g x)
    (err : Random.average g ≤ 1/(q:ℚ)) :
    q * (univ.filter fun x => ¬P x).card ≤ Fintype.card X := by
  have a : (0:ℚ) < q := by exact_mod_cast pos
  have b : (0:ℚ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  rw [Random.average,div_le_div_iff₀ b a,one_mul,mul_comm] at err
  have u : (∑ _ ∈ univ.filter (fun x => ¬P x), (1:ℚ)) ≤ ∑ x, g x := by
    rw [sum_filter]
    apply sum_le_sum
    intro x _
    by_cases h : P x <;> simpa [h] using good x
  rw [sum_const,nsmul_eq_mul,mul_one] at u
  exact_mod_cast ((mul_le_mul_of_nonneg_left u a.le).trans err)

open Classical in
theorem regular_runtime (m : Mode) (hn : 1 < n) (p : Parameters I.graph D C r) :
    n^21*(univ.filter fun x : Seed n C r =>
      ¬Successful I m D C r (runReal m p x)).card ≤ Fintype.card (Seed n C r) := by
  obtain ⟨cp,dp,rp,b,lo,hi⟩ := margins p
  refine tail_of_indicator (Nat.pow_pos (Nat.zero_lt_of_lt hn)) _ _ ?_
    (integer_runtime I m hn dp cp rp b lo hi)
  intro x
  rw [loss]
  split
  · split <;> norm_num
  · rename_i fail
    rw [ite_eq_right (fun h => fail (run_success hn m p x h))]

open Classical in
theorem theorem_4_1 (hn : 1 < n) (p : Parameters I.graph D C r) :
    n^21*(univ.filter fun x : Seed n C r =>
      ¬Successful I .three D C r (runReal .three p x)).card ≤ Fintype.card (Seed n C r) :=
  regular_runtime .three hn p

open Classical in
theorem theorem_5_3 (hn : 1 < n) (p : Parameters I.graph D C r) :
    n^21*(univ.filter fun x : Seed n C r =>
      ¬Successful I .five D C r (runReal .five p x)).card ≤ Fintype.card (Seed n C r) :=
  regular_runtime .five hn p

end Spanning.Price
