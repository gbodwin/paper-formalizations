import OpponentIndifference.Examples
noncomputable section
open Set
namespace OpponentIndifference.System

def quarter : System := capped (1/4) (by norm_num) (by norm_num)

theorem quarter_d (x y : ℝ) : quarter.d x y = clip (1/4) (x-y) := by unfold quarter; exact make_d x y

theorem quarter_K (x y : ℝ) : quarter.K x y = 1 := by unfold quarter; exact make_K x y

theorem quarter_sonas : quarter.Sonas 1 (1/4) := capped_sonas _ _

theorem quarter_close (x y : ℝ) : quarter.Close (1/2) x y := by
  rw [Close,quarter_d,clip]
  exact ⟨lt_min (by norm_num) ((show -(1/2 : ℝ) < -(1/4) by norm_num).trans_le
    (le_max_left ..)),(min_le_left ..).trans_lt (by norm_num)⟩

/-- With P = 1/2, changing the opponent changes the gain even at delta = 0. -/
theorem gain_witness :
    quarter.gain 0 1 0 0 = 1/4 ∧ quarter.gain 0 1 (-1) (-1) = 0 := by
  norm_num [lemma1,quarter_K,quarter_d,clip,min_def,max_def]

theorem quarter_not_oi : ¬ quarter.POI (1/2) := by
  rintro ⟨g,hg⟩
  have e := (hg 0 1 0 (quarter_close ..) (quarter_close ..)).trans
    (hg 0 1 (-1) (quarter_close ..) (quarter_close ..)).symm
  linarith [gain_witness.1,gain_witness.2]

theorem short_radius_counterexample :
    ¬ quarter.Trivial univ ∧ quarter.SonasLike ∧ quarter.PK (1/2) ∧
      ¬ quarter.PS (1/2) ∧ ¬ quarter.LocalS (1/2) := by
  exact ⟨(show quarter.Matched (1/4) from ⟨1,1/4,quarter_sonas,one_mul _⟩).nontrivial,
    ⟨1,1/4,quarter_sonas⟩,⟨1,fun x y _ => quarter_K x y⟩,
    fun h => quarter_not_oi h.oi,
    fun h => quarter_not_oi ((lemma17 (by norm_num)).mpr h).oi⟩

theorem plateau_counterexample :
    0 < quarter.d 1 0 ∧ quarter.d 1 0 ≤ 1/2 ∧
    quarter.PBis (quarter.d 1 0) (fun x => 1*x) ∧ ¬ quarter.Sonas 1 1 := by
  have e : quarter.d 1 0 = 1/4 := by norm_num [quarter_d,clip,min_def,max_def]
  exact ⟨by linarith,quarter.bound ..,quarter_sonas.band (by linarith),
    fun h => by linarith [h.endpoint]⟩

/-- A genuinely nontrivial, globally opponent indifferent example. -/
def boundedSkill := make (fun x y => clip (1/4) x - clip (1/4) y) (fun _ _ => 1)
  (((clip_cont _).comp continuous_fst).sub ((clip_cont _).comp continuous_snd))
  (fun _ _ _ h => sub_le_sub (clip_mono _ h) le_rfl)
  (fun x y => by
    have a : clip (1/4) x ≤ 1/4 := min_le_left ..
    have b : -(1/4) ≤ clip (1/4) y := le_min (by norm_num) (le_max_left ..)
    linarith)
  (fun _ _ => by ring) (fun _ _ => rfl) (fun _ _ => one_pos)

theorem bounded_bis : boundedSkill.Bis univ (clip (1/4)) :=
  fun x _ y _ => make_d x y

theorem global_example :
    ¬ boundedSkill.Trivial univ ∧ boundedSkill.OI univ ∧ ¬ boundedSkill.FullScale := by
  obtain ⟨c,hc⟩ := bounded_bis.bounded
  have h := lemma9 (R := boundedSkill) (S := univ)
    ⟨1,fun x _ y _ => make_K x y⟩ ⟨_,c,hc,bounded_bis⟩
  refine ⟨?_,h,theorem4 h⟩
  intro t
  have e := (bounded_bis 1 trivial 0 trivial).symm.trans (t 1 trivial 0 trivial)
  norm_num [clip,min_def,max_def] at e

end OpponentIndifference.System
