import Success
namespace MLWAS.Continuous.Original.Draw
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {G : MLWAS.Graph V} {H : Edges V}
  {P : Finset (V × V)}

def pass (G : MLWAS.Graph V) (H : Edges V) (P : Finset (V × V)) (T : Finset V) :=
  16*(Coin.remainder G H P T).card ≤ P.card ∧ (T.card:ℝ) ≤ 4096 * Real.sqrt P.card

def q0 (P : Finset (V × V)) := Real.sqrt P.card / Fintype.card V

def failMass (G : MLWAS.Graph V) (P : Finset (V × V)) (H : Edges V) :=
  ∑ T ∈ (univ : Finset V).powerset, law (amp (q0 P)) T * if pass G H P T then 0 else 1

theorem q_bounds (hp : P.Nonempty) :
    0 ≤ q0 P ∧ q0 P ≤ 1 ∧ (Fintype.card V:ℝ)*q0 P = Real.sqrt P.card := by
  have n : 0 < (Fintype.card V:ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨hp.choose.1⟩)
  have size : P.card ≤ (Fintype.card V)^2 := by
    simpa [Fintype.card_prod,sq] using card_le_univ P
  unfold q0
  exact ⟨by positivity,(div_le_one n).mpr
    ((Real.sqrt_le_iff).mpr ⟨n.le,by exact_mod_cast size⟩),mul_div_cancel₀ _ n.ne'⟩

theorem ready_mass (hp : P.Nonempty) {r : ℕ}
    (size : (r:ℝ) ≤ 8*Real.sqrt P.card) (ok : ∀ e ∈ P, Coin.Ready G H r e.1 e.2) :
    failMass G P H ≤ 1/2 := by
  obtain ⟨l,h,b⟩ := q_bounds hp
  obtain ⟨p,t,s⟩ := amp_bounds l h
  have u : (r:ℝ) ≤ 8*q0 P*Fintype.card V := by rw [mul_assoc,mul_comm (q0 P),b]; exact size
  have rem := expected_rem l h u (Fintype.card_pos_iff.mpr ⟨hp.choose.1⟩) ok
  let z := Real.sqrt P.card
  have pc : 0 < (P.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hp)
  have zpos : 0 < z := Real.sqrt_pos_of_pos pc
  have samp : (∑ T ∈ (univ : Finset V).powerset, law (amp (q0 P)) T * (T.card:ℝ)) ≤ 1024*z := by
    rw [expected]
    apply (mul_le_mul_of_nonneg_left s (Nat.cast_nonneg _)).trans
    rw [mul_left_comm,b]
  have point : ∀ T : Finset V,
      (law (amp (q0 P)) T * if pass G H P T then 0 else 1) * (P.card*4096*z) ≤
      law (amp (q0 P)) T * (Coin.remainder G H P T).card * (16*4096*z) +
      law (amp (q0 P)) T * T.card * P.card := by
    intro T
    have m := positive p t T
    split
    · simp only [mul_zero,zero_mul]
      positivity
    next bad =>
      rw [mul_one]
      by_cases a : 16*(Coin.remainder G H P T).card ≤ P.card
      · have y : 4096*z ≤ T.card := le_of_not_ge fun e => bad ⟨a,e⟩
        apply le_add_of_nonneg_of_le (by positivity)
        convert mul_le_mul_of_nonneg_left y
          (show 0 ≤ law (amp (q0 P)) T * P.card by positivity) using 1 <;> ring
      · have y : (P.card:ℝ) ≤ 16*(Coin.remainder G H P T).card :=
          by exact_mod_cast (le_of_not_ge a)
        apply le_add_of_le_of_nonneg _ (by positivity)
        convert mul_le_mul_of_nonneg_left y
          (show 0 ≤ law (amp (q0 P)) T * 4096*z by positivity) using 1 <;> ring
  apply le_of_mul_le_mul_right _ (show 0 < (P.card:ℝ)*4096*z by positivity)
  rw [failMass,sum_mul]
  apply (sum_le_sum (fun T _ => point T)).trans
  rw [sum_add_distrib,← sum_mul,← sum_mul]
  apply (add_le_add (mul_le_mul_of_nonneg_right rem (by positivity))
    (mul_le_mul_of_nonneg_right samp pc.le)).trans
  exact le_of_eq (by ring)

theorem trial (G : MLWAS.Graph V) (hp : P.Nonempty) :
    ∃ H ⊆ G.E, failMass G P H ≤ 1/2 ∧ ∀ T, pass G H P T →
      Stage G 64 P (Coin.remainder G H P T) H T := by
  obtain ⟨H,sub,c,r,_,b,ok⟩ := prem G P hp
  refine ⟨H,sub,ready_mass hp (by linarith) ok,?_⟩
  intro T good
  refine ⟨sub,filter_subset ..,good.1,?_,c,?_⟩
  · exact fun e he no => by_contra fun m => no (mem_filter.mpr ⟨he,m⟩)
  · unfold root4
    rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt (by positivity)]
    exact ⟨by positivity,by linarith [good.2]⟩

end
end MLWAS.Continuous.Original.Draw
