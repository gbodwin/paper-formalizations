import PublicGoods.Paths
set_option autoImplicit false
noncomputable section
open Set unitInterval
namespace PublicGoods.Slices
variable {ι : Type} [Fintype ι] {K : Set (Vec ι)} {lo : ℝ} {x : Vec ι}

/-- A slice may depend on the current upper bound, not just the initial point. -/
def Descends (K : Set (Vec ι)) (lo : ℝ) :=
  ∀ z ∈ K, ∀ r : ℝ, lo ≤ r → r ≤ mass z → ∃ y ∈ K, y ≤ z ∧ mass y = r

theorem finite_chain (hd : Descends K lo) (r : I → ℝ) (hr : Monotone r)
    (h0 : ∀ t, lo ≤ r t) (s : Finset I) (hx : x ∈ K) (hx' : ∀ t ∈ s, r t ≤ mass x) :
    ∃ f : I → Vec ι, Monotone f ∧ (∀ t, f t ∈ K ∧ f t ≤ x) ∧
      ∀ t ∈ s, mass (f t) = r t := by
  classical
  induction s using Finset.induction_on_max generalizing x with
  | empty => exact ⟨fun _ => x, monotone_const, fun _ => ⟨hx, le_rfl⟩, by simp⟩
  | insert t s hs ih =>
    obtain ⟨y,hy,hyx,hmy⟩ := hd x hx _ (h0 t) (hx' t (by simp))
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
      · simp
        exact hmy
      simpa [(hs u hus).not_ge] using he u hus

theorem path (hk : IsCompact K) (hd : Descends K lo) (hx : x ∈ K) (hl : lo ≤ mass x) :
    ∃ y ∈ K, y ≤ x ∧ mass y = lo ∧ JoinedIn K y x := by
  let r := fun t : I => lo + t.val * (mass x - lo)
  have hm := sub_nonneg.mpr hl
  have hr : Monotone r := fun s t h => add_le_add_right (mul_le_mul_of_nonneg_right (show s.val ≤ t.val from h) hm) _
  have h0 : ∀ t, lo ≤ r t := fun t => le_add_of_nonneg_right (mul_nonneg t.prop.1 hm)
  let F := univ.pi (fun _ : I => K ∩ Iic x) ∩ {f : I → Vec ι | Monotone f}
  have hcl : IsClosed {f : I → Vec ι | Monotone f} := by
    have he : {f : I → Vec ι | Monotone f} =
        ⋂ u, ⋂ v, ⋂ (_ : u ≤ v), {f : I → Vec ι | f u ≤ f v} := by
      ext f; simp only [mem_ofPred_eq, mem_iInter, Monotone]
    rw [he]
    exact isClosed_iInter fun u => isClosed_iInter fun v => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply u) (continuous_apply v)
  have hf : IsCompact F := (isCompact_univ_pi fun _ =>
    hk.inter_right isClosed_Iic).inter_right hcl
  obtain ⟨f,⟨hmem,hmono⟩,he⟩ := hf.inter_iInter_nonempty
    (fun t => {g | mass (g t) = r t})
    (fun t => isClosed_eq (mass_cont.comp (continuous_apply t)) continuous_const)
    (fun s => by
      obtain ⟨g,hg,hgy,hge⟩ := finite_chain hd r hr h0 s hx
        (fun t _ => by simpa [r] using hr (show t ≤ 1 from t.prop.2))
      exact ⟨g,⟨fun t _ => hgy t, hg⟩, mem_iInter₂.mpr hge⟩)
  have eq : ∀ t, mass (f t) = r t := mem_iInter.mp he
  have hf' := fun t => hmem t (mem_univ t)
  have hc : Continuous f := cont_of_mass hmono (by
    simp_rw [eq]
    exact continuous_const.add (continuous_subtype_val.mul continuous_const))
  have h1 : f 1 = x :=
    eq_of_le_of_not_lt (hf' 1).2 (fun h => (mass_strict h).ne (by simp [eq,r]))
  exact ⟨f 0,(hf' 0).1,(hf' 0).2,by simp [eq,r],⟨⟨f,hc⟩,rfl,h1⟩,fun t => (hf' t).1⟩
end PublicGoods.Slices
