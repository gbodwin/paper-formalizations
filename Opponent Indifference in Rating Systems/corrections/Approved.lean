import OpponentIndifference.Calibration

/-! Author-approved correction of the example following Theorem 1 on p. 6.
Theorem 4 and its chain-count argument are unchanged. -/
noncomputable section
open Set OpponentIndifference OpponentIndifference.System
namespace Approved

def Calibrated (R : System) (S : Set ℝ) :=
  ∀ t ∈ S, t+400 ∈ S → R.σ (t+400) t = 3/4

def AffineBisector (R : System) (S : Set ℝ) :=
  ∃ m k : ℝ, R.Bis S (fun x => m*x+k)

variable {R : System} {S : Set ℝ}

theorem whole_line (h : R.OI univ) (c : Calibrated R univ) : False :=
  global_calibration_impossible h (fun t => c t trivial trivial)

theorem affine_bound (s : S.OrdConnected) (c : Calibrated R S) (f : AffineBisector R S)
    {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) : b-a ≤ 800 := by
  by_contra! e
  have hy : a+400 ∈ S := s.out ha hb ⟨by linarith,by linarith⟩
  obtain ⟨m,k,t⟩ := f
  have lin : R.Bis S (fun x => m*x) := fun x hx y hy' => by
    rw [t x hx y hy']
    ring
  exact e.not_ge (affine_spread lin ha hb ha hy (c a ha hy))

/-- All 400-point comparisons lying in the realized interval are calibrated.
No continuity of the adjustments or global calibration is used. -/
theorem realized_interval (s : S.OrdConnected) (h : R.OI S) (c : Calibrated R S)
    {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) :
    |b-a| < 1200 ∧ (AffineBisector R S → |b-a| ≤ 800) := by
  refine ⟨abs_lt.mpr ⟨by linarith [spread_bound h c s hb ha],spread_bound h c s ha hb⟩,
    fun f => abs_le.mpr ⟨by linarith [affine_bound s c f hb ha],affine_bound s c f ha hb⟩⟩

theorem linear_on_witness : AffineBisector spreadModel (Icc (-400) 400) := by
  refine ⟨1/1600,0,fun x hx y hy => ?_⟩
  have eq (z : ℝ) (hz : z ∈ Icc (-400:ℝ) 400) :
      clip (1/4) (z/1600) = z/1600 :=
    clip_eq (abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩)
  have e := spread_bis x trivial y trivial
  dsimp only at e
  rw [eq _ hx,eq _ hy] at e
  rw [e]
  ring

theorem sharp_affine :
    let I := Icc (-400:ℝ) 400
    spreadModel.OI univ ∧ spreadModel.OI I ∧ Calibrated spreadModel I ∧
      AffineBisector spreadModel I ∧
      (-400:ℝ) ∈ I ∧ (400:ℝ) ∈ I ∧ |(400:ℝ)-(-400)| = 800 ∧
      spreadModel.σ 400 (-400) = 1 ∧
      (-350:ℝ) ∈ I ∧ (350:ℝ) ∈ I ∧ |(350:ℝ)-(-350)| = 700 ∧
      spreadModel.σ 350 (-350) = 15/16 ∧ spreadModel.α 350 (-350) = 1/16 := by
  obtain ⟨oi,c,_⟩ := spread_counterexample
  obtain ⟨g,hg⟩ := oi
  refine ⟨⟨g,hg⟩,⟨g,fun x _ u _ y _ => hg x trivial u trivial y trivial⟩,c,
    linear_on_witness,?_⟩
  norm_num [spreadModel,make,clip,min_def,max_def]

end Approved
