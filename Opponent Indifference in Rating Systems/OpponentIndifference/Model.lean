import OpponentIndifference.Paper
noncomputable section
open Set Filter Topology
namespace OpponentIndifference.System
variable {R : System} {P a b x y u m s : ℝ} {S : Set ℝ} {f : ℝ → ℝ}

theorem score_split (w d' l : ℝ) (h : w+d'+l = 1) :
    (w+d'/2)+(l+d'/2) = 1 := by linarith

theorem rescale_skill (R : System) :
    ∃ T : System, T.σ = R.σ ∧ T.α ≠ R.α ∧ ∀ x y, T.α x y = 2*R.α x y := by
  let T : System := { R with
    α := fun x y => 2*R.α x y
    nonneg := fun x y => mul_nonneg (by norm_num) (R.nonneg x y)
    pos := fun x y => by linarith [R.pos x y]
    fair := fun x y => by linarith [R.fair x y] }
  refine ⟨T,rfl,?_,fun _ _ => rfl⟩
  intro h
  have e : 2*R.α 0 0 = R.α 0 0 := congrFun (congrFun h 0) 0
  linarith [R.pos 0 0]

theorem arbitrary_flat (k : ℝ → ℝ → ℝ) (e : ∀ x y, k x y = k y x)
    (p : ∀ x y, 0 < k x y) :
    ∃ T : System, T.Trivial univ ∧ T.K = k ∧ ∀ x u y v, T.gain x u y v = 0 := by
  let T := make (fun _ _ => 0) k continuous_const (fun _ => monotone_const)
    (fun _ _ => by norm_num) (fun _ _ => by simp) e p
  have t : T.Trivial univ := fun x _ y _ => make_d x y
  exact ⟨T,t,funext (fun x => funext (make_K x)),t.zero⟩

/-- Consequential and nonnegative alone do not guarantee a monotone fair curve. -/
theorem invalid_adjustment :
    ∃ α : ℝ → ℝ → ℝ, (∀ x y, 0 ≤ α x y) ∧
      (∀ x y, 0 < α x y + α y x) ∧ ¬ ∃ T : System, T.α = α := by
  refine ⟨fun x y => if x < y then 1 else 2,fun x y => by dsimp only; split <;> norm_num,
    fun x y => by dsimp only; split_ifs <;> norm_num,?_⟩
  rintro ⟨T,h⟩
  have e := T.recover 1 0
  rw [h] at e
  norm_num at e
  have m : T.σ 0 0 ≤ T.σ 1 0 := T.mono 0 zero_le_one
  linarith [T.draw 0 0]

/-- A win must net α(x,y), a loss must net −α(y,x). -/
theorem pot_accounting (R : System) (x y : ℝ) :
    R.K x y - R.α y x = R.α x y ∧
    R.K x y - R.α x y = R.α y x ∧
    quarter.K 1 0 - quarter.α 1 0 ≠ quarter.α 1 0 := by
  refine ⟨by simp [K],by simp [K],?_⟩
  have e := quarter_d 1 0
  norm_num [d,clip,min_def,max_def] at e
  rw [quarter.adjust,quarter_K]
  linarith [quarter.draw 1 0]

theorem stake_algebra {c d' : ℝ} (ha : 0 < a) (hb : 0 < b) (hn : d' ≠ 0)
    (e : a*c = b*d') (g : b*c = a*d') : a = b := by
  have q : (a+b)*c = (a+b)*d' := by linarith
  rw [mul_left_cancel₀ (add_pos ha hb).ne' q] at e
  exact mul_right_cancel₀ hn e

theorem Bis.translate (h : R.Bis S f) (k : ℝ) : R.Bis S (fun x => f x + k) :=
  fun x hx y hy => by rw [h x hx y hy]; ring

theorem shift_identity (h : R.Strong S) (hx : x ∈ S) (hu : u ∈ S)
    {δ : ℝ} (hy : x+δ ∈ S) (hv : u+δ ∈ S) :
    R.σ x u = R.σ u (u+δ) - R.σ u (x+δ) + 1/2 := by
  have e := h.shift hx hy hu hv (by ring)
  have t := h.oi.lemma6 hx hu hy
  unfold d at *
  linarith

theorem shift_typo :
    quarter.Strong (Ioo (-1/8) (1/8)) ∧
    quarter.σ 0 (1/16) ≠ quarter.σ 0 (1/16+0) - quarter.σ (1/16) (0+0) + 1/2 := by
  constructor
  · apply lemma13 (m := 1) ⟨1,fun x _ y _ => quarter_K ..⟩
    exact fun x hx y hy => quarter_sonas.2.2 x y
      (abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩)
  have e := quarter_d (1/16) 0
  norm_num [d,clip,min_def,max_def] at e
  rw [add_zero,add_zero]
  linarith

theorem profile_zero (hx : x ∈ S)
    (eq : ∀ u ∈ S, ∀ v ∈ S, R.σ u v = f (u-v)) : f 0 = 1/2 ∧ f 0 ≠ 0 := by
  have e := eq x hx x hx
  rw [sub_self] at e
  constructor <;> linarith [R.draw x x]

theorem centered_add (h : R.Strong S) (b' : R.Bis S f)
    (hz : (0:ℝ) ∈ S) (n : f 0 = 0) (hx : x ∈ S) (hy : y ∈ S) (hs : x+y ∈ S) :
    f (x+y) = f x + (R.σ y 0 - 1/2) ∧ f (x+y) = f x + f y := by
  have e := h.shift hs hx hy hz (by ring)
  rw [b' _ hs _ hx] at e
  change f (x+y) = f x + R.d y 0 ∧ _
  constructor <;> linarith [b' y hy _ hz]

end OpponentIndifference.System
