import Encode
namespace Emulator
open AdditiveLB SimpleGraph
open scoped Classical
noncomputable section

theorem size {n j : ℕ} (m : ℕ) (hn : 1 ≤ n) (a : ℝ) (aj : 1 ≤ a*j) :
    Fintype.card (Code n m) ≤ 2^((3+4*(⌈(n:ℝ)^a⌉₊*j))*m) := by
  let t := ⌈(n:ℝ)^a⌉₊
  have nr : (1:ℝ) ≤ n := by exact_mod_cast hn
  have le : n ≤ t^j := by
    have h : (n:ℝ) ≤ (t:ℝ)^j := calc
      _ = (n:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
      _ ≤ (n:ℝ)^(a*j) := Real.rpow_le_rpow_of_exponent_le nr aj
      _ = ((n:ℝ)^a)^j := Real.rpow_mul_natCast (by positivity) a j
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) _
    exact_mod_cast h
  have exp : n ≤ 2^(t*j) := by
    rw [pow_mul]
    exact le.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le j)
  have edge : Fintype.card (Edge n) ≤ n*n := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using
      Fintype.card_le_of_surjective _ (@Sym2.mk_surjective (Fin n))
  rw [Fintype.card_fun,Fintype.card_fin,pow_mul]
  apply Nat.pow_le_pow_left
  rw [Fintype.card_option,Fintype.card_prod,Fintype.card_fin]
  calc
    _ ≤ n*n*(2*n*n+2)+1 := Nat.add_le_add_right (Nat.mul_le_mul_right _ edge) _
    _ ≤ 8*n^4 := by
      have a : 1 ≤ n*n := Nat.mul_pos hn hn
      nlinarith [Nat.mul_le_mul_left (n*n) a]
    _ ≤ 8*(2^(t*j))^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left exp _)
    _ = _ := by rw [pow_add,Nat.mul_comm 4, ← pow_mul]; rfl

/-- No two-sided emulator of arbitrary nonnegative real weights on the
original vertices can save a fixed power of n in the edge budget. -/
theorem emulator_lower (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ C : ℝ, 0 ≤ C → ∀ n₀ : ℕ, ∃ n ≥ n₀,
      ∃ G : Graph n, ∀ (H : Graph n) (w : Weight n),
      (Nat.card H.edgeSet : ℝ) ≤ C*(n:ℝ)^(4/3-ε) → ¬ Models G H w ((n:ℝ)^δ) := by
  let a := ε/2
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨e,he,f⟩ := four_thirds a ha
  obtain ⟨j,hj⟩ := exists_nat_gt (1/a)
  have aj : 1 ≤ a*j := by nlinarith [(div_lt_iff₀ ha).mp hj]
  let δ := min 1 e
  refine ⟨δ,lt_min one_pos he,fun C hc n₀ ↦ ?_⟩
  obtain ⟨n,hn,hard⟩ := labelled f ((3+8*j)*C) 3 (by positivity) (by norm_num) (n₀+1)
  have n1 : 1 ≤ n := by omega
  have nr : (1:ℝ) ≤ n := by exact_mod_cast n1
  have np : 0 < (n:ℝ) := by linarith
  have er : (n:ℝ)^δ ≤ n := (Real.rpow_le_rpow_of_exponent_le nr
    (min_le_left 1 e)).trans_eq (Real.rpow_one _)
  have le : 2*(n:ℝ)^δ+1 ≤ 3*(n:ℝ)^e := by
    have r := Real.rpow_le_rpow_of_exponent_le nr (min_le_right (1:ℝ) e)
    unfold δ
    linarith [Real.one_le_rpow nr he.le]
  let m := ⌊C*(n:ℝ)^(4/3-ε)⌋₊
  have cap : (((3+4*(⌈(n:ℝ)^a⌉₊*j))*m : ℕ) : ℝ) ≤ (3+8*j)*C*(n:ℝ)^(4/3-a) := by
    have t := Nat.ceil_lt_add_one (show 0 ≤ (n:ℝ)^a by positivity)
    have u := Real.one_le_rpow nr ha.le
    have b : 3+4*((⌈(n:ℝ)^a⌉₊:ℝ)*j) ≤ (3+8*j)*(n:ℝ)^a := by
      nlinarith [mul_le_mul_of_nonneg_right t.le (Nat.cast_nonneg j : (0:ℝ) ≤ j)]
    push_cast
    refine (mul_le_mul b (Nat.floor_le (by positivity : (0:ℝ) ≤ C*(n:ℝ)^(4/3-ε)))
      (by positivity) (by positivity)).trans_eq ?_
    rw [show 4/3-a = a+(4/3-ε) by unfold a; ring,Real.rpow_add np]
    ring
  obtain ⟨G,hG⟩ := obstruction hard er le cap (size m n1 a aj)
  exact ⟨n,by omega,G,fun H w h ↦ hG H w (Nat.le_floor h)⟩
end
end Emulator
