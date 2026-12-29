import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.FunProp

/-! Removing finitely many points from a connected surface preserves
preconnectedness. No triangulation or classification is used. -/
noncomputable section
namespace UniqueShortestPaths.TwoSheets
open Set Metric Topology
open scoped Classical
variable {X : Type*} [TopologicalSpace X]

theorem annulus (c : ℂ) (r : ℝ) : IsPreconnected (ball c r \ {c}) := by
  let f := fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I) + c
  have h : Continuous f := by unfold f; fun_prop
  have eq : ball c r \ {c} = f '' (Ioo 0 r ×ˢ univ) := by
    ext z
    constructor
    · rintro ⟨hz,hne⟩
      have h' : z ≠ c := hne
      rw [mem_ball,dist_eq_norm] at hz
      exact ⟨(‖z-c‖,Complex.arg (z-c)),⟨⟨norm_pos_iff.mpr (sub_ne_zero.mpr h'),hz⟩,
        mem_univ _⟩,by simp [f,Complex.norm_mul_exp_arg_mul_I]⟩
    rintro ⟨⟨a,b⟩,⟨⟨ha,hb⟩,_⟩,rfl⟩
    have he : dist (f (a,b)) c = a := by
      simp [f,dist_eq_norm,Complex.norm_exp,abs_of_pos ha]
    exact ⟨mem_ball.mpr (he.trans_lt hb),ne_of_apply_ne (fun w => dist w c)
      (by rw [he,dist_self]; exact ha.ne')⟩
  rw [eq]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ h.continuousOn

variable [ChartedSpace ℂ X] [T2Space X]

omit [T2Space X] in
theorem small {S : Set X} (ho : IsOpen S) {p : X} (hp : p ∈ S) :
    ∃ U, IsOpen U ∧ p ∈ U ∧ U ⊆ S ∧ IsPreconnected (U \ {p}) := by
  let e := chartAt ℂ p
  have hs : p ∈ e.source := mem_chart_source ℂ p
  obtain ⟨r,hr,h⟩ := Metric.isOpen_iff.mp (e.isOpen_inter_preimage_symm ho) (e p)
    ⟨e.map_source hs,show e.symm (e p) ∈ S by rwa [e.left_inv hs]⟩
  let U := e.source ∩ e ⁻¹' ball (e p) r
  refine ⟨U,e.isOpen_inter_preimage isOpen_ball,⟨hs,mem_ball_self hr⟩,?_,?_⟩
  · intro x hx
    have hm : e.symm (e x) ∈ S := (h hx.2).2
    rwa [e.left_inv hx.1] at hm
  have eq : U \ {p} = e.symm '' (ball (e p) r \ {e p}) := by
    ext x
    constructor
    · rintro ⟨⟨hx,hy⟩,hn⟩
      exact ⟨e x,⟨hy,fun he => hn (e.injOn hx hs he)⟩,e.left_inv hx⟩
    rintro ⟨y,⟨hy,hn⟩,rfl⟩
    have ht := (h hy).1
    exact ⟨⟨e.map_target ht,show e (e.symm y) ∈ ball (e p) r by rw [e.right_inv ht]; exact hy⟩,
      fun he => hn ((e.right_inv ht).symm.trans (congrArg e he))⟩
  rw [eq]
  exact (annulus _ _).image _ (e.continuousOn_symm.mono fun _ hx => (h hx.1).1)

theorem remove {S : Set X} (ho : IsOpen S) (hs : IsPreconnected S) (p : X) :
    IsPreconnected (S \ {p}) := by
  by_cases hp : p ∈ S
  · obtain ⟨U,hu,hpU,hsub,hpre⟩ := small ho hp
    apply isPreconnected_closed_iff.mpr
    intro A B ha hb hcov hA hB
    have meets (C D : Set X) (hc : IsClosed C) (hd : IsClosed D)
        (h : S \ {p} ⊆ C ∪ D) (hc' : ((S \ {p}) ∩ C).Nonempty)
        (hd' : ((S \ {p}) ∩ D).Nonempty) (hne : ¬ ((S \ {p}) ∩ (C ∩ D)).Nonempty) :
        ((U \ {p}) ∩ C).Nonempty := by
      by_contra hn
      have out (x) (hx : x ∈ S \ {p}) (hxc : x ∈ C) : x ∉ U :=
        fun hxu => hn ⟨x,⟨hxu,hx.2⟩,hxc⟩
      have cover : S ⊆ (C ∩ Uᶜ) ∪ insert p D := by
        intro x hx
        by_cases he : x = p
        · exact .inr (.inl he)
        exact (h ⟨hx,he⟩).imp (fun m => ⟨m,out x ⟨hx,he⟩ m⟩) (fun m => .inr m)
      obtain ⟨x,hx,hxc⟩ := hc'
      obtain ⟨y,hy,hyd⟩ := hd'
      obtain ⟨z,hz,⟨hzc,hzu⟩,hzd⟩ := isPreconnected_closed_iff.mp hs _ _
        (hc.inter hu.isClosed_compl) (isClosed_singleton.union hd) cover
        ⟨x,hx.1,hxc,out x hx hxc⟩ ⟨y,hy.1,.inr hyd⟩
      have hz' : z ≠ p := fun he => hzu (he.symm ▸ hpU)
      exact hne ⟨z,⟨hz,hz'⟩,hzc,Or.resolve_left hzd hz'⟩
    by_contra hn
    have h₁ := meets A B ha hb hcov hA hB hn
    have h₂ := meets B A hb ha (by rwa [union_comm]) hB hA (by rwa [inter_comm B A])
    obtain ⟨x,hx,hx'⟩ := isPreconnected_closed_iff.mp hpre _ _ ha hb
      (fun _ h => hcov ⟨hsub h.1,h.2⟩) h₁ h₂
    exact hn ⟨x,⟨hsub hx.1,hx.2⟩,hx'⟩
  have eq : S \ {p} = S := Set.ext fun x => ⟨fun h => h.1,
    fun hx => ⟨hx,fun h => hp ((show x = p from h) ▸ hx)⟩⟩
  rwa [eq]

theorem punctures [ConnectedSpace X] {T : Set X} (hT : T.Finite) :
    IsPreconnected Tᶜ := by
  induction T, hT using Set.Finite.induction_on with
  | empty => simpa using (isPreconnected_univ : IsPreconnected (univ : Set X))
  | @insert p T _ ht ih =>
    rw [show (insert p T)ᶜ = Tᶜ \ {p} by ext; simp [and_comm]]
    exact remove ht.isClosed.isOpen_compl ih p

end UniqueShortestPaths.TwoSheets
end
