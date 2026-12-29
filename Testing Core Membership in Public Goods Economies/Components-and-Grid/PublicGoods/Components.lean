import PublicGoods.Slices
import PublicGoods.Appendix
set_option autoImplicit false
noncomputable section
open Set
namespace PublicGoods.Economy
variable {ι : Type} [Fintype ι] {E : Economy ι} {a x y z : Vec ι}

theorem dominated_compact (E : Economy ι) (a : Vec ι) : IsCompact (E.D a) :=
  (isCompact_Icc : IsCompact (Box (ι := ι))).of_isClosed_subset
    (isClosed_Icc.isClosed_le E.cont continuousOn_const) (fun _ h => h.1)

/-- In each coordinate, compare with the profile that contributed the own action. -/
theorem dominated_inf (hx : x ∈ E.D a) (hy : y ∈ E.D a) : x ⊓ y ∈ E.D a := by
  have hb : x ⊓ y ∈ Box :=
    ⟨le_inf hx.1.1 hy.1.1,inf_le_left.trans hx.1.2⟩
  refine ⟨hb,fun i => ?_⟩
  rcases le_total (x i) (y i) with hi|hi
  · exact (E.own_mono hb hx.1 inf_le_left i (min_eq_left hi)).trans (hx.2 i)
  exact (E.own_mono hb hy.1 inf_le_right i (min_eq_right hi)).trans (hy.2 i)

theorem connected_compact (hx : x ∈ E.D a) : IsCompact (connectedComponentIn (E.D a) x) := by
  have h := connectedComponentIn_subset (E.D a) x
  apply (E.dominated_compact a).of_isClosed_subset _ h
  exact isClosed_of_closure_subset
    (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hx))
      (closure_minimal h (E.dominated_compact a).isClosed))

theorem connected_inf (hy : y ∈ connectedComponentIn (E.D a) x)
    (hz : z ∈ connectedComponentIn (E.D a) x) :
    y ⊓ z ∈ connectedComponentIn (E.D a) x := by
  let C := connectedComponentIn (E.D a) x
  let f : Vec ι → Vec ι := fun w => y ⊓ w
  have hf : Continuous f := continuous_pi fun i => continuous_const.inf (continuous_apply i)
  have hs : f '' C ⊆ E.D a := by
    rintro _ ⟨w,hw,rfl⟩
    exact dominated_inf (connectedComponentIn_subset _ _ hy) (connectedComponentIn_subset _ _ hw)
  have he : y ∈ f '' C := ⟨y,hy,inf_idem _⟩
  have hh := (isPreconnected_connectedComponentIn.image f hf.continuousOn).subset_connectedComponentIn he hs
  rw [connectedComponentIn_eq hy]
  exact hh ⟨z,hz,rfl⟩

theorem connected_least (hx : x ∈ E.D a) : ∃ m, IsLeast (connectedComponentIn (E.D a) x) m := by
  obtain ⟨m,hm,hmin⟩ := (connected_compact hx).exists_isMinOn
    ⟨x,mem_connectedComponentIn hx⟩ mass_cont.continuousOn
  refine ⟨m,hm,fun y hy => ?_⟩
  have he : m ⊓ y = m := eq_of_le_of_not_lt inf_le_left fun h =>
    (mass_strict h).not_ge (hmin (connected_inf hm hy))
  exact he.ge.trans inf_le_right

theorem connected_join {m : Vec ι} (hx : x ∈ E.D a)
    (hl : IsLeast (connectedComponentIn (E.D a) x) m)
    (hy : y ∈ connectedComponentIn (E.D a) x) : JoinedIn (E.D a) m y := by
  have hd : Slices.Descends (connectedComponentIn (E.D a) x) (mass m) := by
    intro z hz r hr hrz
    have hf : Continuous (fun w : Vec ι => mass (z ⊓ w)) :=
      mass_cont.comp (continuous_pi fun i => continuous_const.inf (continuous_apply i))
    obtain ⟨w,hw,he⟩ := isPreconnected_connectedComponentIn.intermediate_value hl.1 hz
      hf.continuousOn (show r ∈ Icc (mass (z ⊓ m)) (mass (z ⊓ z)) from by
        simpa [inf_eq_right.mpr (hl.2 hz)] using (show r ∈ Icc (mass m) (mass z) from ⟨hr,hrz⟩))
    exact ⟨_,connected_inf hz hw,inf_le_left,he⟩
  obtain ⟨z,hz,_,he,γ,hγ⟩ := Slices.path (connected_compact hx) hd hy
    (mass_strict.monotone (hl.2 hy))
  have h : m = z := eq_of_le_of_not_lt (hl.2 hz) fun h => (mass_strict h).ne he.symm
  subst z
  exact ⟨γ,fun t => connectedComponentIn_subset _ _ (hγ t)⟩

theorem component_eq (hx : x ∈ E.D a) :
    pathComponentIn (E.D a) x = connectedComponentIn (E.D a) x := by
  ext y
  constructor
  · rintro ⟨γ,hγ⟩
    exact (isPreconnected_range γ.continuous).subset_connectedComponentIn
      ⟨0,γ.source⟩ (range_subset_iff.mpr hγ) ⟨1,γ.target⟩
  intro hy
  obtain ⟨_,hl⟩ := connected_least hx
  exact (connected_join hx hl (mem_connectedComponentIn hx)).symm.trans (connected_join hx hl hy)

/-- Appendix A.2, footnote 7, without assuming any core or interior condition. -/
theorem footnote7 (hx : x ∈ E.D a) :
    IsClosed (pathComponentIn (E.D a) x) ∧
    IsCompact (pathComponentIn (E.D a) x) ∧
    ∃ m, IsLeast (pathComponentIn (E.D a) x) m ∧
      Supported {i | 0 < m i} m ∧ ∀ i, 0 < m i → E.u m i = E.u a i := by
  have hk : IsCompact (pathComponentIn (E.D a) x) := (component_eq hx).symm ▸ connected_compact hx
  obtain ⟨m,hm⟩ : ∃ m, IsLeast (pathComponentIn (E.D a) x) m := by
    rw [component_eq hx]; exact connected_least hx
  have hj : JoinedIn (E.D a) x m := hm.1
  exact ⟨hk.isClosed,hk,m,hm,claim6 hj.target_mem fun _ h hp => h.not_ge (hm.2 (hj.trans hp))⟩
end PublicGoods.Economy
