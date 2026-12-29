import Potential
namespace Better.Balls
open Real

theorem every_stage (t : ℕ) :
    let r := (4/3:ℝ)*4^t
    (¬ ∃ k : ℕ, (k:ℝ) = 2*r) ∧ ⌊4*r⌋₊ = 2*⌊2*r⌋₊+1 := by
  have p : ∃ k : ℕ, (4:ℝ)^t = 3*k+1 := by
    induction t with
    | zero => exact ⟨0,by norm_num⟩
    | succ t ih =>
      obtain ⟨k,hk⟩ := ih
      exact ⟨4*k+1,by rw [pow_succ,hk];push_cast;ring⟩
  obtain ⟨k,hk⟩ := p
  rw [hk]
  intro r
  have lo : (↑(8*k+2:ℕ):ℝ) < 2*r := by unfold r;push_cast;linarith
  have hi : 2*r < (↑(8*k+2:ℕ):ℝ)+1 := by unfold r;push_cast;linarith
  have f : ⌊2*r⌋₊ = 8*k+2 := (Nat.floor_eq_iff (by positivity)).mpr ⟨lo.le,hi⟩
  constructor
  · rintro ⟨j,eq⟩
    rw [← eq,Nat.floor_natCast] at f
    rw [f] at eq
    exact lo.ne eq
  rw [f]
  apply (Nat.floor_eq_iff (by positivity)).mpr
  unfold r
  constructor <;> push_cast <;> linarith

/-- The conflict persists for every n ≥ 3 within the balanced interval,
regardless of graph, growth factor or stopping index. -/
theorem balanced_conflict {n : ℕ} (hn : 3 ≤ n) :
    ∃ E : ℝ, 1 ≤ E ∧ E ≤ (n:ℝ)^(1/3:ℝ) ∧
      let β := (n:ℝ)^(3/7:ℝ)/E^(9/7:ℝ)
      β = 4/3 ∧ ∀ t : ℕ, let r := β*4^t
        (¬ ∃ k : ℕ, (k:ℝ) = 2*r) ∧ ⌊4*r⌋₊ = 2*⌊2*r⌋₊+1 := by
  have m : (3:ℝ) ≤ n := by exact_mod_cast hn
  have np : (0:ℝ) < n := by linarith
  have a : (4:ℝ)/3 ≤ (n:ℝ)^(1/3:ℝ) := by
    apply (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by decide : 3 ≠ 0)).mp
    rw [third np.le]
    linarith
  let q := (n:ℝ)^(3/7:ℝ)/(4/3)
  have lo : 1 ≤ q := by
    apply (one_le_div (by norm_num : (0:ℝ) < 4/3)).mpr
    exact a.trans (rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  have hi : q ≤ (n:ℝ)^(3/7:ℝ) := div_le_self (by positivity) (by norm_num)
  have qp : 0 < q := by linarith
  refine ⟨q^(7/9:ℝ),one_le_rpow lo (by norm_num),?_,?_⟩
  · apply (rpow_le_rpow qp.le hi (show (0:ℝ) ≤ 7/9 by norm_num)).trans
    rw [← rpow_mul np.le,show (3/7:ℝ)*(7/9)=1/3 by norm_num]
  dsimp only
  rw [← rpow_mul qp.le,show (7/9:ℝ)*(9/7)=1 by norm_num,rpow_one]
  have beta : (n:ℝ)^(3/7:ℝ)/q = 4/3 := by unfold q;field_simp
  rw [beta]
  exact ⟨rfl,every_stage⟩
end Better.Balls
