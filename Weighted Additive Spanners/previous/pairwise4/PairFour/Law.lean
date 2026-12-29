import PairFour.Benefits
open Finset
namespace WA.Exec.Demand
variable {V : Type} [LinearOrder V] [Fintype V] {q : ℕ}
local notation "n" => Fintype.card V

noncomputable section
def law (V : Type) [Fintype V] (q : ℕ) :=
  (bern V (rate (q^2) (Fintype.card V))).independent (bern V (rate (q^3) (Fintype.card V)))

theorem trial_spec (N : Network V) (hn : 0 < n) (hq : 0 < q) {P : Finset (V × V)}
    (hp : #P ≤ q^7) :
    Trial (law V q) (trial N P q) N.real P (6*n*q^2) (4*N.real.W) := by
  let μ := bern V (rate (q^2) n)
  let r := rate (q^3) (Fintype.card V)
  let ν := bern V r
  let ρ := μ.independent ν
  refine ⟨trial_sub N hp,?_,?_⟩
  · have m := mean_le (V := V) (q^3) hn
    rw [first_moment] at m
    have sq := (second_moment (V := V) r).trans
      (add_le_add m (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) r.lo) m 2))
    have left : ρ.avg (fun z => (#z.1:ℝ)) ≤ ((q^2:ℕ):ℝ) :=
      (μ.left ν (fun S => (#S:ℝ))).le.trans (mean_le _ hn)
    have right : ρ.avg (fun z => (#z.2:ℝ)^2) ≤ ((q^3:ℕ):ℝ) + ((q^3:ℕ):ℝ)^2 :=
      (μ.right ν (fun S => (#S:ℝ)^2)).le.trans sq
    have b := add_le_add (mul_le_mul_of_nonneg_right left (Nat.cast_nonneg n))
      (add_le_add (ρ.const ((3*n*q^2:ℕ):ℝ)).le
        (mul_le_mul_of_nonneg_right right (Nat.cast_nonneg (n/q^4))))
    rw [← Law.scale,← Law.scale,← Law.add,← Law.add] at b
    refine le_trans ?_ (b.trans ?_)
    · exact ρ.mono fun z => by exact_mod_cast trial_size N hp z
    have mid : (q^3 + (q^3)^2)*(n/q^4) ≤ 2*(n*q^2) := by
      calc
        _ ≤ ((q^3)^2 + (q^3)^2)*(n/q^4) := Nat.mul_le_mul_right _
          (Nat.add_le_add (Nat.le_self_pow (by decide) _) le_rfl)
        _ = 2*((q^4*(n/q^4))*q^2) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_div_le ..))
    exact_mod_cast (show q^2*n + (3*n*q^2 + (q^3+(q^3)^2)*(n/q^4)) ≤ 6*n*q^2 by
      rw [mul_comm (q^2) n,mul_assoc 6,mul_assoc 3]; omega)
  intro p mem
  rcases alternatives N hq mem with ok|⟨sz,long⟩|⟨l,t,near⟩
  · exact le_trans (by norm_num : (1:ℝ)/49 ≤ 1) (Law.surely _ _ ok).symm.le
  · have big : n ≤ 6*q^2*#(far N q p) :=
      sz.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
    apply le_trans (by norm_num : (1:ℝ)/49 ≤ 1/7)
    apply (good_hit _ (T := (far N q p)) (sufficient hn big)).trans
    unfold Law.prob
    rw [← μ.left ν]
    exact ρ.mono (fun z => ind_mono (long z))
  apply (good_both r (sufficient hn l) (sufficient hn t)).trans
  unfold Law.prob
  rw [← μ.right ν]
  exact ρ.mono (fun z => ind_mono (fun h => near z h.1 h.2))

end
end WA.Exec.Demand
