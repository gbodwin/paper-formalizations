import OpponentIndifference.Counterexamples
noncomputable section
open Set
namespace OpponentIndifference.System
variable {R T : System} {m s P : ℝ}

theorem recover (R : System) (x y : ℝ) : R.σ x y = R.α y x / (R.α x y + R.α y x) := by
  apply (eq_div_iff (R.pos x y).ne').mpr
  change R.σ x y * R.K x y = R.α y x
  rw [R.adjust y x,R.kc y x]
  exact mul_comm _ _

theorem unique_skill (h : R.α = T.α) : R.σ = T.σ := by
  funext x y
  rw [R.recover,T.recover,h]

theorem fair_iff (σ α : ℝ → ℝ → ℝ) (hd : ∀ x y, σ x y + σ y x = 1) :
    (∀ x y, α x y * σ x y - α y x * σ y x = 0) ↔
    (∀ x y, α x y = (α x y + α y x) * σ y x) := by
  constructor
  · intro h x y
    linear_combination h x y - α x y * hd x y
  · intro h x y
    linear_combination h x y + α x y * hd x y

/-- Equation (1), with n steps and n+1 ratings. No ordering assumption is needed. -/
theorem finite_chain (h : R.OI univ) (r : ℕ → ℝ) {p : ℝ} (n : ℕ)
    (hr : ∀ i < n, p ≤ R.σ (r (i+1)) (r i)) :
    n*p - ((n:ℝ)-1)/2 ≤ R.σ (r n) (r 0) := by
  induction n with
  | zero => have e := R.diag (r 0); unfold d at e; rw [Nat.cast_zero]; linarith
  | succ n ih =>
    have e := h.lemma6 (mem_univ (r (n+1))) (mem_univ (r n)) (mem_univ (r 0))
    unfold d at e
    rw [Nat.cast_succ]
    linarith [ih (fun i hi => hr i (Nat.lt_succ_of_lt hi)),hr n (Nat.lt_succ_self n)]

theorem length_bound (h : R.OI univ) (r : ℕ → ℝ) {p : ℝ} (hp : 1/2 < p) (n : ℕ)
    (hr : ∀ i < n, p ≤ R.σ (r (i+1)) (r i)) :
    (n:ℝ)+1 ≤ 2*p/(2*p-1) := by
  apply (le_div_iff₀ (by linarith : 0 < 2*p-1)).mpr
  linarith [finite_chain h r n hr,(R.prob (r n) (r 0)).2]

theorem three_ratings (h : R.OI univ) (r : ℕ → ℝ) (n : ℕ)
    (hr : ∀ i < n, 3/4 ≤ R.σ (r (i+1)) (r i)) : n+1 ≤ 3 := by
  have bound : (n:ℝ)+1 ≤ 3 := by linarith [length_bound h r (by norm_num) n hr]
  exact_mod_cast bound

theorem Sonas.full (h : R.Sonas m s) : R.FullScale := by
  refine ⟨m*s+1/2,by linarith [mul_pos h.1 h.2.1],fun n => n*s,?_,fun n => ?_⟩
  · exact fun i j e => mul_lt_mul_of_pos_right (Nat.cast_lt.mpr e) h.2.1
  have t : ((n+1 : ℕ) : ℝ)*s - n*s = s := by rw [Nat.cast_succ]; ring
  have r := h.2.2 ((n+1 : ℕ)*s) (n*s) (by rw [t,abs_of_pos h.2.1])
  unfold d at r
  dsimp only
  rw [Nat.cast_succ] at r ⊢
  linarith

theorem Sonas.close_iff (h : R.Sonas m s) (x y : ℝ) :
    R.Close (m*s) x y ↔ |x-y| < s := by
  have eq : R.d x y = m*x - m*y → (R.Close (m*s) x y ↔ |x-y| < s) := by
    intro e
    rw [Close,e,← mul_sub,← mul_neg,abs_lt,mul_lt_mul_iff_right₀ h.1,mul_lt_mul_iff_right₀ h.1]
  exact ⟨fun t => (eq (h.band le_rfl x y t)).mp t,
    fun t => (eq (h.2.2 x y t.le)).mpr t⟩

theorem tie_iff (R : System) (x y : ℝ) : R.d x y = 0 ↔ R.σ x y = 1/2 :=
  sub_eq_zero

theorem Bis.extend_range {S : Set ℝ} {f : ℝ → ℝ} (b : R.Bis S f) :
    ∃ (g : ℝ → ℝ) (c : ℝ), (∀ x, g x ∈ Icc c (c+1/2)) ∧ EqOn f g S ∧ R.Bis S g := by
  classical
  obtain ⟨c,hc⟩ := b.bounded
  let g := fun x => if x ∈ S then f x else c
  have e : EqOn f g S := fun x hx => by simp [g,hx]
  refine ⟨g,c,fun x => ?_,e,fun x hx y hy => ?_⟩
  · by_cases m : x ∈ S
    · simpa [g,m] using hc m
    · simp [g,m]
  rw [← e hx,← e hy,b x hx y hy]
end OpponentIndifference.System
