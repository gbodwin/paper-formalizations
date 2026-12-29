import PublicGoods.Descent
set_option autoImplicit false
noncomputable section
open Set unitInterval
namespace PublicGoods
variable {ι : Type} [Fintype ι]

theorem diff_le_mass {x y : Vec ι} (h : x ≤ y) (i : ι) :
    y i - x i ≤ mass y - mass x := by
  unfold mass
  rw [← Finset.sum_sub_distrib]
  exact Finset.single_le_sum (f := fun j => y j - x j)
    (fun j _ => sub_nonneg.mpr (h j)) (Finset.mem_univ i)

theorem cont_of_mass {f : I → Vec ι} (hm : Monotone f)
    (hc : Continuous fun t => mass (f t)) : Continuous f := by
  apply continuous_pi
  intro i
  apply Metric.continuous_iff.mpr
  intro t ε hε
  obtain ⟨δ,hδ,he⟩ := Metric.continuous_iff.mp hc t ε hε
  refine ⟨δ, hδ, fun s hs => lt_of_le_of_lt ?_ (he s hs)⟩
  simp only [Real.dist_eq]
  rcases le_total s t with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr (hm h i)), neg_sub]
    exact (diff_le_mass (hm h) i).trans (by rw [abs_sub_comm]; exact le_abs_self _)
  rw [abs_of_nonneg (sub_nonneg.mpr (hm h i))]
  exact (diff_le_mass (hm h) i).trans (le_abs_self _)

namespace Economy
variable {E : Economy ι} {a x : Vec ι}

theorem Core.chain (hc : E.Core a) (r : I → ℝ) (hr : Monotone r) (h0 : ∀ t, 0 ≤ r t)
    (s : Finset I) (hx : x ∈ E.D a) (hx' : ∀ t ∈ s, r t ≤ mass x) :
    ∃ f : I → Vec ι, Monotone f ∧ (∀ t, f t ∈ E.D a ∧ f t ≤ x) ∧
      ∀ t ∈ s, mass (f t) = r t := by
  classical
  induction s using Finset.induction_on_max generalizing x with
  | empty => exact ⟨fun _ => x, monotone_const, fun _ => ⟨hx, le_rfl⟩, by simp⟩
  | insert t s hs ih =>
    obtain ⟨y,hy,hyx,hmy⟩ := hc.slice hx (h0 t) (hx' t (by simp))
    obtain ⟨g,hg,hgy,he⟩ := ih hy (fun u hu => (hr (hs u hu).le).trans hmy.ge)
    refine ⟨fun u => if t ≤ u then y else g u, ?_, ?_, ?_⟩
    · intro u v huv
      by_cases h : t ≤ u
      · simp [h,h.trans huv]
      by_cases h' : t ≤ v
      · simpa [h,h'] using (hgy u).2
      simpa [h,h'] using hg huv
    · intro u
      by_cases h : t ≤ u
      · simpa [h] using And.intro hy hyx
      simpa [h] using And.intro (hgy u).1 ((hgy u).2.trans hyx)
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl|hus
      · simpa using hmy
      simpa [(hs u hus).not_ge] using he u hus

theorem Core.monotone_path (hc : E.Core a) (hx : x ∈ E.D a) :
    ∃ f : I → Vec ι, Continuous f ∧ Monotone f ∧ f 0 = 0 ∧ f 1 = x ∧
      ∀ t, f t ∈ E.D a ∧ mass (f t) = t.val * mass x := by
  let r := fun t : I => t.val * mass x
  have hm : 0 ≤ mass x := by simpa using mass_strict.monotone hx.1.1
  have hr : Monotone r := fun _ _ h => mul_le_mul_of_nonneg_right h hm
  have h0 : ∀ t, 0 ≤ r t := fun t => mul_nonneg t.prop.1 hm
  let K := univ.pi (fun _ : I => E.D a ∩ Iic x) ∩ {f : I → Vec ι | Monotone f}
  have hcl : IsClosed {f : I → Vec ι | Monotone f} := by
    have he : {f : I → Vec ι | Monotone f} =
        ⋂ u, ⋂ v, ⋂ (_ : u ≤ v), {f : I → Vec ι | f u ≤ f v} := by
      ext f; simp only [mem_ofPred_eq, mem_iInter, Monotone]
    rw [he]
    exact isClosed_iInter fun u => isClosed_iInter fun v => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply u) (continuous_apply v)
  have hd : IsCompact (E.D a) := (isCompact_Icc : IsCompact (Box (ι := ι))).of_isClosed_subset
    (isClosed_Icc.isClosed_le E.cont continuousOn_const) (fun _ h => h.1)
  have hk : IsCompact K := (isCompact_univ_pi fun _ =>
    hd.inter_right isClosed_Iic).inter_right hcl
  obtain ⟨f,⟨hf,hmono⟩,he⟩ := hk.inter_iInter_nonempty
    (fun t => {g | mass (g t) = r t})
    (fun t => isClosed_eq (mass_cont.comp (continuous_apply t)) continuous_const)
    (fun s => by
      obtain ⟨g,hg,hgy,hge⟩ := hc.chain r hr h0 s hx
        (fun t _ => mul_le_of_le_one_left hm t.prop.2)
      exact ⟨g,⟨fun t _ => hgy t, hg⟩, mem_iInter₂.mpr hge⟩)
  have eq : ∀ t, mass (f t) = r t := mem_iInter.mp he
  have hmem := fun t => hf t (mem_univ t)
  refine ⟨f,cont_of_mass hmono ?_, hmono, ?_, ?_, fun t => ⟨(hmem t).1,eq t⟩⟩
  · simp_rw [eq]
    exact continuous_subtype_val.mul continuous_const
  · exact (eq_of_le_of_not_lt (hmem 0).1.1.1 (fun h =>
      (mass_strict h).ne (by simp [eq,r]))).symm
  exact eq_of_le_of_not_lt (hmem 1).2 (fun h => (mass_strict h).ne (by simp [eq,r]))

theorem lemma26 (hc : E.Core a) : IsPathConnected (E.D a) := by
  refine ⟨0, hc.ir.zero, ?_⟩
  intro x hx
  obtain ⟨f,hf,_,h0,h1,he⟩ := hc.monotone_path hx
  exact ⟨⟨⟨f,hf⟩,h0,h1⟩,fun t => (he t).1⟩
end Economy
end PublicGoods
