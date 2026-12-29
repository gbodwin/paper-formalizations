import VFTEmulators.FanTail
namespace VFTEmulators.Online
open Finset
noncomputable section

theorem dominates {r : ℕ} (hr : 4 ≤ r) : r*r ≤ 2^r := by
  induction r,hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    rw [pow_succ]
    nlinarith

/-- Arbitrarily far out the linear counter lower bound beats any
fixed constant and any fixed logarithm power multiplying f d². -/
theorem scales (C L M : ℕ) :
    ∃ q : ℕ, 2 ≤ q ∧ M ≤ q ∧
    C * (Nat.clog 2 (4*q^3))^L * 2 * (2*q)^2 ≤ q^3 := by
  let r := M+C+L+10
  let q := 2^(2^r : ℕ)
  have hr : 4 ≤ r := by unfold r; omega
  have a : r < 2^r := Nat.lt_two_pow_self
  have b : 2^r < q := Nat.lt_two_pow_self
  have hM : M ≤ r := by unfold r; omega
  refine ⟨q,by omega,by omega,?_⟩
  have logs : Nat.clog 2 (4*q^3) ≤ 2^(r+3) := by
    apply Nat.clog_le_of_le_pow
    change 2^2 * (2^(2^r : ℕ))^3 ≤ (2 : ℕ)^(2^(r+3) : ℕ)
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by rw [pow_add 2 r]; omega)
  have e : C+(r+3)*L+3 ≤ 2^r := by
    apply le_trans _ (dominates hr)
    unfold r
    nlinarith
  have cap : C*(Nat.clog 2 (4*q^3))^L*8 ≤ q := by
    calc
      _ ≤ 2^C*(2^(r+3))^L*2^3 := Nat.mul_le_mul_right 8
        (Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left logs _))
      _ = 2^(C+(r+3)*L+3) := by rw [← pow_mul,← pow_add,← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) e
  exact le_trans (by ring_nf; exact le_rfl : _ ≤ (C*(Nat.clog 2 (4*q^3))^L*8)*q^2)
    ((Nat.mul_le_mul_right _ cap).trans_eq (by ring))

theorem obey_mono {m d A B : ℕ} (h : A ≤ B) : obey m d A ⊆ obey m d B := by
  classical
  intro c m
  exact mem_filter.mpr ⟨mem_univ _,fun j hj => ((mem_filter.mp m).2 j hj).trans h⟩

/-- Negation of a uniform Õ(f d²) estimate for the printed arbitrary-witness
Algorithm 1. The multiplier M on success probability is arbitrary. -/
theorem no_polylog_tail (C L M : ℕ) :
    ∃ q : ℕ, 2 ≤ q ∧ M ≤ q ∧
      let m := branches q
      let n := Fintype.card (Node m)
      let d := 2*q
      n = 4*q^3 ∧ d^3 = 2*n ∧
      (∀ c : Tape m d, (plan m).Legal (record c) c 2) ∧
      (M+1) * (obey m d (C*(Nat.clog 2 n)^L * 2 * d^2)).card <
        Fintype.card (Tape m d) := by
  obtain ⟨q,hq,big,growth⟩ := scales C L M
  obtain ⟨size,exactD,run,tail⟩ := lemma_2_3_failure hq
  refine ⟨q,hq,big,size,exactD,run,?_⟩
  rw [size]
  let Ω := Tape (branches q) (2*q)
  let S := obey (branches q) (2*q) (C * (Nat.clog 2 (4*q^3))^L * 2 * (2*q)^2)
  have le : (2*q)^2 * S.card ≤ 2*Fintype.card Ω :=
    (Nat.mul_le_mul_left _ (card_le_card (obey_mono growth))).trans tail
  have pos : 0 < Fintype.card Ω := by
    let : NeZero ((2*q)^2) := ⟨by positivity⟩
    exact Fintype.card_pos
  have strict : 2*(M+1) < (2*q)^2 := by nlinarith
  by_cases h : S.card = 0
  · change (M+1)*S.card < Fintype.card Ω
    rw [h,mul_zero]
    exact pos
  have aux := (Nat.mul_lt_mul_of_pos_right strict (Nat.pos_of_ne_zero h)).trans_le le
  change (M+1)*S.card < Fintype.card Ω
  rw [mul_assoc] at aux
  omega

end
end VFTEmulators.Online
