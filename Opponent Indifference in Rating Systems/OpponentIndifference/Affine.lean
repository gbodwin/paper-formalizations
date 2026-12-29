import OpponentIndifference.Characterization
noncomputable section
open Set Filter Topology
namespace OpponentIndifference

def Mid (S : Set ℝ) (f : ℝ → ℝ) :=
  ∀ x ∈ S, ∀ᶠ t in 𝓝 (0:ℝ), f (x-t) + f (x+t) = 2*f x

variable {S : Set ℝ} {f : ℝ → ℝ} {a b : ℝ}

theorem near (h : IsOpen S) {x : ℝ} (hx : x ∈ S) :
    ∀ᶠ t in 𝓝 (0:ℝ), x-t ∈ S ∧ x+t ∈ S := by
  have l : Continuous (fun t : ℝ => x-t) := continuous_const.sub continuous_id
  have r : Continuous (fun t : ℝ => x+t) := continuous_const.add continuous_id
  exact (l.continuousAt.eventually (h.eventually_mem (by simpa))).and
    (r.continuousAt.eventually (h.eventually_mem (by simpa)))

/-- A local midpoint identity rules out an interior leftmost maximum above the boundary. -/
theorem maximum (ab : a ≤ b) (c : ContinuousOn f (Icc a b)) (m : Mid (Icc a b) f)
    (l : f a = 0) (r : f b = 0) (x : ℝ) (hx : x ∈ Icc a b) : f x ≤ 0 := by
  by_contra! h
  obtain ⟨z,hz,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ab) c
  let A := Icc a b ∩ f ⁻¹' {f z}
  have k : IsCompact A := isCompact_Icc.of_isClosed_subset
    (c.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨w,⟨hw,he⟩,hmin⟩ := k.exists_isMinOn ⟨z,hz,rfl⟩ continuousOn_id
  change f w = f z at he
  have pos : 0 < f w := he.symm ▸ h.trans_le (hmax hx)
  have inside : w ∈ Ioo a b := ⟨lt_of_le_of_ne hw.1 (by rintro rfl; linarith),
    lt_of_le_of_ne hw.2 (by rintro rfl; linarith)⟩
  have e := (m w hw).and (near isOpen_Ioo inside)
  obtain ⟨t,⟨eq,u,v⟩,ht⟩ := (e.filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin (s := Ioi (0:ℝ)))).exists
  have left : f (w-t) ≤ f z := hmax (Ioo_subset_Icc_self u)
  have right : f (w+t) ≤ f z := hmax (Ioo_subset_Icc_self v)
  have u' : w-t ∈ A := ⟨Ioo_subset_Icc_self u,show f (w-t) = f z by linarith⟩
  exact (not_le.mpr (sub_lt_self w ht)) (hmin u')

theorem onSegment (ab : a < b) (c : ContinuousOn f (Icc a b)) (m : Mid (Icc a b) f) :
    ∃ u v : ℝ, ∀ x ∈ Icc a b, f x = u*x+v := by
  let u := (f b-f a)/(b-a)
  let v := f a-u*a
  let g := fun x => f x - (u*x+v)
  have cg : ContinuousOn g (Icc a b) :=
    c.sub ((continuousOn_const.mul continuousOn_id).add continuousOn_const)
  have mg : Mid (Icc a b) g := by
    intro x hx
    filter_upwards [m x hx] with t ht
    unfold g
    linarith
  have ng : Mid (Icc a b) (fun x => -g x) := by
    intro x hx
    filter_upwards [mg x hx] with t ht
    linarith
  have l : g a = 0 := by unfold g v; ring
  have r : g b = 0 := by
    have h : u * (b-a) = f b - f a := div_mul_cancel₀ _ (sub_ne_zero.mpr ab.ne')
    unfold g v
    linarith
  refine ⟨u,v,fun x hx => ?_⟩
  have a₁ := maximum ab.le cg mg l r x hx
  have a₂ := maximum ab.le cg.neg ng (by simp [l]) (by simp [r]) x hx
  exact sub_eq_zero.mp (le_antisymm a₁ (neg_nonpos.mp a₂))

theorem affine (s : S.OrdConnected) (c : ContinuousOn f S) (m : Mid S f) :
    ∃ u : ℝ, ∀ x ∈ S, ∀ y ∈ S, f x - f y = u*x-u*y := by
  by_cases e : ∃ a ∈ S, ∃ b ∈ S, a < b
  · obtain ⟨a,ha,b,hb,ab⟩ := e
    let u := (f b-f a)/(b-a)
    have point (x : ℝ) (hx : x ∈ S) : f x - f a = u*x-u*a := by
      have left : min a x ∈ S := by rcases min_choice a x with h|h <;> rwa [h]
      have right : max b x ∈ S := by rcases max_choice b x with h|h <;> rwa [h]
      have sub := s.out left right
      have lt := (min_le_left a x).trans_lt (ab.trans_le (le_max_left b x))
      obtain ⟨v,w,hw⟩ := onSegment lt (c.mono sub) (fun y hy => m y (sub hy))
      have ea := hw a ⟨min_le_left ..,ab.le.trans (le_max_left ..)⟩
      have eb := hw b ⟨(min_le_left ..).trans ab.le,le_max_left ..⟩
      have ex := hw x ⟨min_le_right ..,le_max_right ..⟩
      have eq : u = v := (div_eq_iff (sub_ne_zero.mpr ab.ne')).mpr (by linarith)
      rw [eq]
      linarith
    exact ⟨u,fun x hx y hy => by linarith [point x hx,point y hy]⟩
  push Not at e
  refine ⟨0,fun x hx y hy => ?_⟩
  rw [le_antisymm (e y hy x hx) (e x hx y hy)]
  ring

theorem lemma15 {A : ℝ} (c : ContinuousOn f (Ioo (-A) A))
    (h : ∀ x ∈ Ioo (-A) A, ∀ y ∈ Ioo (-A) A, x+y ∈ Ioo (-A) A → f (x+y) = f x + f y) :
    ∃ u : ℝ, ∀ x ∈ Ioo (-A) A, f x = u*x := by
  by_cases p : 0 < A
  · have z : (0:ℝ) ∈ Ioo (-A) A := ⟨neg_lt_zero.mpr p,p⟩
    have m : Mid (Ioo (-A) A) f := by
      intro x hx
      filter_upwards [near isOpen_Ioo hx,isOpen_Ioo.eventually_mem z] with t ht t0
      have e := h (x-t) ht.1 t t0 (by simpa)
      rw [sub_add_cancel] at e
      linarith [h x hx t t0 ht.2]
    obtain ⟨u,hu⟩ := affine ordConnected_Ioo c m
    have e := h 0 z 0 z (by simpa)
    rw [zero_add] at e
    exact ⟨u,fun x hx => by linarith [hu x hx 0 z]⟩
  exact ⟨0,fun x hx => by linarith [hx.1,hx.2]⟩
end OpponentIndifference
