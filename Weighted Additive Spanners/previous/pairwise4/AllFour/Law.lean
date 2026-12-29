import AllFour.Trial
open Finset
namespace WA.Exec.Four
variable {V : Type} [LinearOrder V] [Fintype V] {q : ℕ}
local notation "n" => Fintype.card V

noncomputable section
def law (V : Type) [Fintype V] (q : ℕ) (hq : 0 < q) :=
  (bern V (rate (q^2) (Fintype.card V))).independent (bern V (reciprocal (q^2) (Nat.pow_pos hq)))

theorem trial_spec (N : Network V) (hn : 0 < n) (hq : 0 < q) (lo : n ≤ q^5)
    (P : Finset (V × V)) :
    Trial (law V q hq) (trial N q) N.real P (6*n*q^2) (4*N.real.W) := by
  let μ := bern V (rate (q^2) n)
  let r := reciprocal (q^2) (Nat.pow_pos hq)
  let ν := bern V r
  let ρ := μ.independent ν
  refine ⟨trial_sub N q,?_,?_⟩
  · have m := meanReciprocal (d := q^2) (Nat.pow_pos hq) (k := q^3)
      (lo.trans (by apply le_of_eq; ring))
    rw [first_moment] at m
    have sq := (second_moment (V := V) r).trans
      (add_le_add m (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) r.lo) m 2))
    have left : ρ.avg (fun z => (#z.1:ℝ)) ≤ ((q^2:ℕ):ℝ) :=
      (μ.left ν (fun S => (#S:ℝ))).le.trans (mean_le _ hn)
    have right : ρ.avg (fun z => (#z.2:ℝ)^2) ≤ ((q^3:ℕ):ℝ) + ((q^3:ℕ):ℝ)^2 :=
      (μ.right ν (fun S => (#S:ℝ)^2)).le.trans sq
    have b := add_le_add (mul_le_mul_of_nonneg_right left (Nat.cast_nonneg n))
      (add_le_add (ρ.const ((n*q^2:ℕ):ℝ)).le
        (mul_le_mul_of_nonneg_right right (Nat.cast_nonneg (n/q^4))))
    rw [← Law.scale,← Law.scale,← Law.add,← Law.add] at b
    refine le_trans ?_ (b.trans ?_)
    · exact ρ.mono fun z => by exact_mod_cast trial_size N q z
    have mid : (q^3 + (q^3)^2)*(n/q^4) ≤ 2*(n*q^2) := by
      calc
        _ ≤ ((q^3)^2 + (q^3)^2)*(n/q^4) := Nat.mul_le_mul_right _
          (Nat.add_le_add (Nat.le_self_pow (by decide) _) le_rfl)
        _ = 2*((q^4*(n/q^4))*q^2) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_div_le ..))
    exact_mod_cast (show q^2*n + (n*q^2 + (q^3+(q^3)^2)*(n/q^4)) ≤ 6*n*q^2 by
      rw [mul_comm (q^2) n,mul_assoc 6]; omega)
  intro p _
  rcases alternatives N hq p with ok|⟨sz,long⟩|⟨l,t,near⟩
  · exact le_trans (by norm_num : (1:ℝ)/49 ≤ 1) (Law.surely _ _ ok).symm.le
  · have big : n ≤ 6*q^2*#(targets N q p).far :=
      sz.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
    apply le_trans (by norm_num : (1:ℝ)/49 ≤ 1/7)
    apply (good_hit _ (T := (targets N q p).far) (sufficient hn big)).trans
    unfold Law.prob
    rw [← μ.left ν]
    exact ρ.mono (fun z => ind_mono (long z))
  have enough (T : Finset V) (h : q^2 ≤ #T) : 1 ≤ 6*#T*r.p := by
    change 1 ≤ 6*(#T:ℝ)*(1/((q^2:ℕ):ℝ))
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity : 0 < ((q^2:ℕ):ℝ)),one_mul]
    exact_mod_cast (show q^2 ≤ 6*#T by omega)
  apply (good_both r (enough _ l) (enough _ t)).trans
  unfold Law.prob
  rw [← μ.right ν]
  exact ρ.mono (fun z => ind_mono (fun h => near z h.1 h.2))

end
end WA.Exec.Four
