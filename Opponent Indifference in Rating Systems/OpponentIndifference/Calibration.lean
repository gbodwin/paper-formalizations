import OpponentIndifference.Paper
noncomputable section
open Set Filter Topology
namespace OpponentIndifference.System
variable {R : System} {P a b x y u m s : ℝ} {S : Set ℝ} {f : ℝ → ℝ}

/-- A uniform calibration for all real ratings contradicts global OI. -/
theorem global_calibration_impossible (h : R.OI univ)
    (c : ∀ t : ℝ, R.σ (t+400) t = 3/4) : False := by
  apply theorem4 h
  refine ⟨3/4, by norm_num, fun n => (n:ℝ)*400, ?_, fun n => ?_⟩
  · exact fun i j e => mul_lt_mul_of_pos_right (Nat.cast_lt.mpr e) (by norm_num)
  dsimp only
  rw [Nat.cast_succ,add_mul,one_mul,c]

/-- Three steps are impossible even on a restricted interval. -/
theorem spread_bound (h : R.OI S)
    (c : ∀ t ∈ S, t+400 ∈ S → R.σ (t+400) t = 3/4)
    (s' : S.OrdConnected) (ha : a ∈ S) (hb : b ∈ S) : b-a < 1200 := by
  by_contra! e
  have h₁ : a+400 ∈ S := s'.out ha hb ⟨by linarith,by linarith⟩
  have h₂ : a+400+400 ∈ S := s'.out ha hb ⟨by linarith,by linarith⟩
  have h₃ : a+400+400+400 ∈ S := s'.out ha hb ⟨by linarith,by linarith⟩
  have f₁ := h.lemma6 h₂ h₁ ha
  have f₂ := h.lemma6 h₃ h₂ ha
  unfold d at f₁ f₂
  linarith [c _ ha h₁,c _ h₁ h₂,c _ h₂ h₃,(R.prob (a+400+400+400) a).2]

theorem affine_spread (h : R.Bis S (fun t => m*t)) (ha : a ∈ S) (hb : b ∈ S)
    (hx : x ∈ S) (hy : x+400 ∈ S) (c : R.σ (x+400) x = 3/4) : b-a ≤ 800 := by
  have ht := h _ hy _ hx
  unfold d at ht
  have e : m = 1/1600 := by linarith
  rw [e] at h
  linarith [h _ hb _ ha,R.bound b a]

def spreadModel : System := make
  (fun x y => clip (1/4) (x/1600) - clip (1/4) (y/1600)) (fun _ _ => 1)
  (((clip_cont _).comp (continuous_fst.div_const _)).sub
    ((clip_cont _).comp (continuous_snd.div_const _)))
  (fun _ _ _ h => sub_le_sub (clip_mono _ (div_le_div_of_nonneg_right h (by norm_num))) le_rfl)
  (fun x y => by
    have l : -(1/4) ≤ clip (1/4) (y/1600) := le_min (by norm_num) (le_max_left ..)
    have r : clip (1/4) (x/1600) ≤ 1/4 := min_le_left ..
    linarith)
  (fun _ _ => by ring) (fun _ _ => rfl) (fun _ _ => one_pos)

theorem spread_bis : spreadModel.Bis univ (fun t => clip (1/4) (t/1600)) :=
  fun x _ y _ => make_d x y

theorem spread_counterexample :
    spreadModel.OI univ ∧
    (∀ t ∈ Icc (-400:ℝ) 400, t+400 ∈ Icc (-400:ℝ) 400 →
      spreadModel.σ (t+400) t = 3/4) ∧
    ∃ l ∈ Ioo (-400:ℝ) 400, ∃ r ∈ Ioo (-400:ℝ) 400, 600 < r-l := by
  obtain ⟨c,hc⟩ := spread_bis.bounded
  refine ⟨lemma9 ⟨1,fun x _ y _ => make_K x y⟩ ⟨_,c,hc,spread_bis⟩,?_,
    -350,by norm_num,350,by norm_num,by norm_num⟩
  intro t ht ht'
  have eq (z : ℝ) (hz : z ∈ Icc (-400:ℝ) 400) :
      clip (1/4) (z/1600) = z/1600 :=
    clip_eq (abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩)
  have e := spread_bis (t+400) trivial t trivial
  dsimp only at e
  rw [d,eq _ ht',eq _ ht] at e
  linarith

/-- For a Sonas curve with flat upper tail, the exact range for ordinary
and strong indifference coincides when the stake is constant. -/
theorem flat_tail_band (h : R.Sonas m s) (k : R.KConst univ)
    (tail : ∀ x y, s < x-y → R.σ x y = R.σ (y+s) y) (_p : 0 < P) :
    (R.POI P ↔ P ≤ m*s) ∧ (R.PS P ↔ P ≤ m*s) := by
  obtain ⟨c,hc⟩ := k
  have rev (e : P ≤ m*s) : R.PS P :=
    linearStrong (h.band e) ⟨c,fun x y _ => hc x trivial y trivial⟩
  have fwd (t : R.POI P) : P ≤ m*s := by
    by_contra! e
    apply theorem4 (R := R) _ h.full
    have bound' (x y : ℝ) : R.d x y ≤ m*s := by
      have eq := h.2.2 (y+s) y (by rw [add_sub_cancel_left,abs_of_pos h.2.1])
      rcases le_or_gt (x-y) s with a|a
      · linarith [show R.d x y ≤ R.d (y+s) y from R.inc y (by linarith)]
      unfold d at *
      rw [tail x y a]
      linarith
    have cl (x y : ℝ) : R.Close P x y :=
      ⟨by linarith [R.sym x y,bound' y x],(bound' x y).trans_lt e⟩
    obtain ⟨g,hg⟩ := t
    exact ⟨g,fun x _ u _ y _ => hg x u y (cl ..) (cl ..)⟩
  exact ⟨⟨fwd,fun e => (rev e).oi⟩,⟨fun t => fwd t.oi,rev⟩⟩

end OpponentIndifference.System
