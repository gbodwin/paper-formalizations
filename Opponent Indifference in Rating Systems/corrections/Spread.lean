import OpponentIndifference.Examples

/-! Supplement to the unnumbered calibration example on printed p. 6. -/
noncomputable section
open Set
namespace Spread
open OpponentIndifference OpponentIndifference.System

variable {R : System} {a b D ε : ℝ}

/-- Extend the centered addition law without assuming continuity of payments. -/
theorem closed_step (h : R.OI (Ioo a b)) {x y z : ℝ} (hx : x ∈ Icc a b)
    (hy : y ∈ Icc a b) (hz : z ∈ Ioo a b) :
    R.d x y = R.d x z - R.d y z := by
  have eq : EqOn (fun t : ℝ × ℝ => R.d t.1 t.2)
      (fun t => R.d t.1 z - R.d t.2 z) ((Ioo a b) ×ˢ (Ioo a b)) :=
    fun _ t => h.lemma6 t.1 t.2 hz
  have e := eq.closure R.dc ((R.dc.comp (continuous_fst.prodMk continuous_const)).sub
    (R.dc.comp (continuous_snd.prodMk continuous_const)))
  rw [closure_prod_eq,closure_Ioo (hz.1.trans hz.2).ne] at e
  exact e (show (x,y) ∈ Icc a b ×ˢ Icc a b from ⟨hx,hy⟩)

/-- The limiting length of an open interval is strictly less than 3D. -/
theorem interval_bound (p : 0 < D) (h : R.OI (Ioo a b))
    (c : ∀ t ∈ Ioo a b, t+D ∈ Ioo a b → R.σ (t+D) t = 3/4) :
    b-a < 3*D := by
  by_contra! ge
  have eq : EqOn (fun t : ℝ => R.d (t+D) t) (fun _ => (1:ℝ)/4) (Ioo a (b-D)) := by
    intro t ht
    dsimp only
    rw [d,c t ⟨ht.1,by linarith [ht.2]⟩ ⟨by linarith [ht.1],by linarith [ht.2]⟩]
    norm_num
  have v := eq.closure (R.dc.comp ((continuous_id.add continuous_const).prodMk continuous_id))
    continuous_const
  rw [closure_Ioo (show a ≠ b-D by linarith)] at v
  have step (t : ℝ) (ht : t ∈ Icc a (b-D)) : R.d (t+D) t = 1/4 := v ht
  have ma : a ∈ Icc a b := ⟨le_rfl,by linarith⟩
  have m₁ : a+D ∈ Ioo a b := ⟨by linarith,by linarith⟩
  have m₂ : a+D+D ∈ Ioo a b := ⟨by linarith,by linarith⟩
  have m₃ : a+D+D+D ∈ Icc a b := ⟨by linarith,by linarith⟩
  have v₁ := closed_step h (Ioo_subset_Icc_self m₂) ma m₁
  have v₂ := closed_step h m₃ ma m₂
  linarith [R.sym a (a+D),R.sym a (a+D+D),R.bound (a+D+D+D) a,
    step a ⟨le_rfl,by linarith⟩,step (a+D) ⟨m₁.1.le,by linarith⟩,
    step (a+D+D) ⟨m₂.1.le,by linarith⟩]

theorem printed_step (h : R.OI (Ioo a b))
    (c : ∀ t ∈ Ioo a b, t+400 ∈ Ioo a b → R.σ (t+400) t = 3/4) :
    b-a < 1200 := by linarith [interval_bound (by norm_num : (0:ℝ) < 400) h c]

theorem earlier_step (h : R.OI (Ioo a b))
    (c : ∀ t ∈ Ioo a b, t+200 ∈ Ioo a b → R.σ (t+200) t = 3/4) :
    b-a < 600 := by linarith [interval_bound (by norm_num : (0:ℝ) < 200) h c]

/-- A continuous ramp of height 1/4 in the last ε units before D. -/
def ramp (D ε x : ℝ) := min (1/4) (max 0 ((x-D+ε)/(4*ε)))

def beta (D ε x : ℝ) := ramp D ε x + ramp D ε (x-D)

theorem beta_mono (e : 0 < ε) : Monotone (beta D ε) := by
  have m : Monotone (ramp D ε) := fun _ _ h => min_le_min le_rfl (max_le_max le_rfl
    (div_le_div_of_nonneg_right (add_le_add_left (sub_le_sub h le_rfl) _) (by positivity)))
  exact fun _ _ h => add_le_add (m h) (m (sub_le_sub h le_rfl))

theorem beta_range (x : ℝ) : beta D ε x ∈ Icc 0 (1/2) := by
  have r (t : ℝ) : ramp D ε t ∈ Icc 0 (1/4) :=
    ⟨le_min (by norm_num) (le_max_left ..),min_le_left ..⟩
  exact ⟨add_nonneg (r x).1 (r (x-D)).1,by unfold beta; linarith [(r x).2,(r (x-D)).2]⟩

theorem beta_cont : Continuous (beta D ε) := by
  have r : Continuous (ramp D ε) :=
    continuous_const.min (continuous_const.max
      (((continuous_id.sub continuous_const).add continuous_const).div_const _))
  exact r.add (r.comp (continuous_id.sub continuous_const))

theorem beta_step (e : 0 < ε) (x : ℝ) (lo : 0 ≤ x) (hi : x+D ≤ 3*D-ε) :
    beta D ε (x+D) - beta D ε x = 1/4 := by
  have pos : 0 < 4*ε := by positivity
  have left : ramp D ε (x-D) = 0 := by
    unfold ramp
    rw [max_eq_left ((div_le_iff₀ pos).mpr (by linarith)),min_eq_right (by norm_num)]
  have right : ramp D ε (x+D) = 1/4 := by
    unfold ramp
    exact min_eq_left (((le_div_iff₀ pos).mpr (by linarith)).trans (le_max_right ..))
  rw [beta,beta,right,add_sub_cancel_right,left]
  ring

def exampleSystem (D ε : ℝ) (e : 0 < ε) : System :=
  make (fun x y => beta D ε x - beta D ε y) (fun _ _ => 1)
    ((beta_cont.comp continuous_fst).sub (beta_cont.comp continuous_snd))
    (fun _ _ _ h => sub_le_sub (beta_mono e h) le_rfl)
    (fun x y => by linarith [(beta_range (D := D) (ε := ε) x).2,
      (beta_range (D := D) (ε := ε) y).1])
    (fun _ _ => by ring) (fun _ _ => rfl) (fun _ _ => one_pos)

/-- For each arbitrarily small ε the model works even on the closed interval. -/
theorem attain (D : ℝ) (e : 0 < ε) :
    ∃ T : System, T.OI univ ∧
      ∀ x ∈ Icc 0 (3*D-ε), x+D ∈ Icc 0 (3*D-ε) → T.σ (x+D) x = 3/4 := by
  let T := exampleSystem D ε e
  have f : T.Bis univ (beta D ε) := fun x _ y _ => make_d x y
  have k : T.KConst univ := ⟨1,fun x _ y _ => make_K x y⟩
  refine ⟨T,lemma9 k ⟨beta D ε,0,?_,f⟩,fun x hx ht => ?_⟩
  · simpa only [zero_add] using (show MapsTo (beta D ε) univ (Icc 0 (1/2)) from
      fun x _ => beta_range x)
  have t := f (x+D) trivial x trivial
  rw [d,beta_step e x hx.1 ht.2] at t
  linarith

theorem sharp (p : 0 < D) {B : ℝ} (lt : B < 3*D) :
    ∃ L : ℝ, 0 < L ∧ B < L ∧ L < 3*D ∧ ∃ T : System, T.OI (Ioo 0 L) ∧
      ∀ x ∈ Ioo 0 L, x+D ∈ Ioo 0 L → T.σ (x+D) x = 3/4 := by
  obtain ⟨L,hL,e⟩ := exists_between (max_lt (by linarith : 0 < 3*D) lt)
  obtain ⟨T,⟨g,hg⟩,c⟩ := attain D (sub_pos.mpr e)
  rw [sub_sub_cancel] at c
  exact ⟨L,(max_lt_iff.mp hL).1,(max_lt_iff.mp hL).2,e,T,
    ⟨g,fun x _ u _ y _ => hg x trivial u trivial y trivial⟩,
    fun x hx hy => c x (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy)⟩

end Spread
