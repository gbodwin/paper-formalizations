import Answer18
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Learn
open Oracle
variable {V : Type} [Fintype V]

def whole (x : ℝ) := ∃ k : ℤ, x = k

theorem whole_sum {f : V → ℝ} (h : ∀ i, whole (f i)) : whole (∑ i, f i) := by
  unfold whole at h
  choose k hk using h
  exact ⟨∑ i, k i,by simp [Int.cast_sum,hk]⟩

omit [Fintype V] in
theorem binary {A : Mat V} (ha : ∀ e, A e = 0 ∨ A e = 1) (e : V × V) : whole (A e) := by
  rcases ha e with h|h
  · exact ⟨0,by simp [h]⟩
  · exact ⟨1,by simp [h]⟩

theorem decoded {d : V → ℝ} (hd : ∀ i, 0 < d i) (hm : mass d = 3)
    (A : Mat V) {τ : ℝ} (ht : 0 < τ) (find : Mat V → Cut V) (r : ℕ) (e : V × V) :
    whole (9/τ * decode d (walk A d τ find r) e) := by
  rw [short A d τ find hd,mul_sum]
  apply whole_sum
  intro i
  by_cases h : inside (chosen A d τ find i.val) e
  · rw [ite_eq_left h,coeff,Oracle.factor,hm]
    split
    · exact ⟨0,by simp⟩
    split
    · exact ⟨1,by push_cast; field_simp; ring⟩
    · exact ⟨-1,by push_cast; field_simp; ring⟩
  · exact ⟨0,by simp [h]⟩

def denominator (A : Mat V) (r : ℕ) := 81 * r * total A

theorem grid_reward [Nonempty V] {A : Mat V} (ha : ∀ e, A e = 0 ∨ A e = 1)
    (hh : ∀ p, 0 ≤ A p) (ht : 0 < total A) {τ : ℝ} (hτ : 0 < τ)
    (find : Mat V → Cut V) {r : ℕ} (hr : 0 < r) {z : V → ℝ} (hz : Prob z) (j : V) :
    whole (denominator A r * scaled A τ find r z j) := by
  obtain ⟨hd,hm⟩ := diag_prop (mu_prob hh ht) hz
  let F := decode (diag A z) (test A τ find r z)
  have eq : denominator A r * scaled A τ find r z j =
      ∑ i, 36 * degree A i * (9/τ * F (i,j))^2 := by
    unfold denominator scaled reward col
    rw [sum_div,mul_sum]
    apply sum_congr rfl
    intro i _
    unfold mu normed
    rw [mass_degree]
    unfold F
    field_simp
    ring
  rw [eq]
  apply whole_sum
  intro i
  obtain ⟨k,hk⟩ := decoded hd hm A hτ find r (i,j)
  obtain ⟨l,hl⟩ : whole (degree A i) := whole_sum (fun j => binary ha (i,j))
  refine ⟨36*l*k^2,?_⟩
  unfold F test
  rw [hk,hl]
  push_cast
  rfl

theorem grid_step {x a : V → ℝ} {G : ℝ} (hg : whole G) (hx : ∀ i, whole (G*x i))
    (ha : ∀ i, whole (G*a i)) (i : V) : whole (G * update x a i) := by
  unfold update
  rcases le_total 0 (x i + (a i - (⌈ev (play x) a⌉₊:ℝ))) with h|h
  · rw [max_eq_right h,mul_add,mul_sub]
    obtain ⟨k,hk⟩ := hx i
    obtain ⟨l,hl⟩ := ha i
    obtain ⟨g,e⟩ := hg
    exact ⟨k + (l - g * ⌈ev (play x) a⌉₊),by rw [hk,hl,e]; push_cast; rfl⟩
  · exact ⟨0,by rw [max_eq_left h]; simp⟩

theorem grid_state [Nonempty V] {A : Mat V} (ha : ∀ e, A e = 0 ∨ A e = 1)
    (ht : 0 < total A) {τ : ℝ} (hτ : 0 < τ)
    (find : Mat V → Cut V) {r : ℕ} (hr : 0 < r) (t : ℕ) :
    let x := run (scaled A τ find r) t
    ∀ i, whole (denominator A r * x i) ∧ 0 ≤ x i ∧ x i ≤ 36 * (r:ℝ) * t := by
  have hh (p) : 0 ≤ A p := by rcases ha p with h|h <;> simp [h]
  have hg : whole (denominator A r) := by
    obtain ⟨k,hk⟩ : whole (total A) := whole_sum (binary ha)
    exact ⟨81*r*k,by unfold denominator; rw [hk]; push_cast; rfl⟩
  induction t with
  | zero =>
    intro x i
    exact ⟨⟨0,by simp [x,run_zero]⟩,le_rfl,by simp [x,run_zero]⟩
  | succ t ih =>
    intro x i
    let z := trial A τ find r t
    have hz : Prob z := play_prob (run_nn _ _)
    have h := small A τ find r (mu_prob hh ht) hτ hz i
    have hu : scaled A τ find r z i ≤ 36*r :=
      (div_le_iff₀ (by positivity : 0 < (r:ℝ) * τ^2 / 36)).mpr (by linarith only [h.2])
    refine ⟨grid_step hg (fun j => (ih j).1) (grid_reward ha hh ht hτ find hr hz) i,
      le_max_left _ _,?_⟩
    unfold x
    rw [run_step,Nat.cast_succ]
    apply max_le (by positivity)
    apply le_trans (add_le_add (ih i).2.2 ((sub_le_self _
      (Nat.cast_nonneg (α := ℝ) _)).trans hu))
    linarith

end GraphRegularity.Learn
