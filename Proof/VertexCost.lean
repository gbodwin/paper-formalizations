import VertexModel
namespace LightEFTSpanners.VertexLower
open SimpleGraph Finset LightSpanners
attribute [local instance] Classical.propDecidable
variable {m f : ℕ}

def wrapPair (m : ℕ) (p : Fin f × Fin f) : Sym2 (Site m f) :=
  s((⟨0,by omega⟩,p.1),(⟨2*m+1,by omega⟩,p.2))

def wrap (m f : ℕ) := (univ : Finset (Fin f × Fin f)).image (wrapPair m)

theorem wrap_of {x y : Site m f} (hx : layer x = 0) (hy : layer y = 2*m+1) :
    s(x,y) ∈ wrap m f := by
  refine mem_image.mpr ⟨(x.2,y.2),mem_univ _,?_⟩
  have ha : (⟨0,by omega⟩ : Fin (2*m+2)) = x.1 := Fin.ext hx.symm
  have hb : (⟨2*m+1,by omega⟩ : Fin (2*m+2)) = y.1 := Fin.ext hy.symm
  simp [wrapPair,ha,hb]

theorem chord_not_band (z : Fin f) (i : Fin m) : chord z i ∉ (band m f).edgeSet := by
  rw [chord,mem_edgeSet]
  intro h
  have hh := h.2
  dsimp [layer,left,right] at hh
  omega

theorem wrap_band {e : Sym2 (Site m f)} (h : e ∈ wrap m f) : e ∈ (band m f).edgeSet := by
  obtain ⟨⟨a,b⟩,_,rfl⟩ := mem_image.mp h
  rw [wrapPair,mem_edgeSet]
  refine ⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
  intro he
  have := congrArg layer he
  dsimp [layer] at this
  omega

noncomputable def dust (m f : ℕ) : ℝ := 1 / ((band m f).edgeFinset.card+1:ℝ)
noncomputable def price (m f : ℕ) (e : Sym2 (Site m f)) : ℝ :=
  if e ∈ wrap m f then 5 else if e ∈ (band m f).edgeSet then dust m f else 1

theorem price_pos (e : Sym2 (Site m f)) : 0 < price m f e := by
  unfold price dust
  split_ifs <;> positivity

theorem price_chord (z : Fin f) (i : Fin m) : price m f (chord z i) = 1 := by
  have hw : chord z i ∉ wrap m f := fun h => chord_not_band z i (wrap_band h)
  simp [price,hw,chord_not_band]

theorem cost_upper (m f : ℕ) : totalWeight (band m f) (price m f) ≤ 1+5*(f:ℝ)^2 := by
  let B := (band m f).edgeFinset
  have hn : (wrap m f).card ≤ f*f := by
    exact card_image_le.trans (by simp)
  have hn' : ((wrap m f).card:ℝ) ≤ (f:ℝ)^2 := by rw [sq]; exact_mod_cast hn
  have hsum : (∑ _e ∈ B, dust m f) ≤ 1 := by
    rw [sum_const,nsmul_eq_mul,dust,mul_one_div]
    apply (div_le_one (by positivity)).mpr
    dsimp [B]
    linarith
  have hsub : B.filter (fun e => e ∈ wrap m f) ⊆ wrap m f := fun _ he => (mem_filter.mp he).2
  have hnum : ((B.filter (fun e => e ∈ wrap m f)).card:ℝ) ≤ (f:ℝ)^2 :=
    le_trans (by exact_mod_cast card_le_card hsub) hn'
  calc
    _ ≤ ∑ e ∈ B, (dust m f + if e ∈ wrap m f then (5:ℝ) else 0) := by
      apply sum_le_sum
      intro e he
      rw [price,ite_eq_left (show e ∈ (band m f).edgeSet from mem_edgeFinset.mp he)]
      have hp : 0 < dust m f := by unfold dust; positivity
      split <;> linarith
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_filter]
      apply add_le_add hsum
      rw [sum_const,nsmul_eq_mul]
      linarith

theorem chord_injective (z : Fin f) : Function.Injective (chord (m:=m) z) := by
  intro i j he
  rw [chord,chord,Sym2.eq_iff] at he
  rcases he with ⟨a,b⟩|⟨a,b⟩ <;>
    have h₁ := congrArg layer a <;> have h₂ := congrArg layer b <;>
    dsimp [layer,left,right] at h₁ h₂ <;> omega

theorem cost_lower {H : SimpleGraph (Site m f)} (z : Fin f)
    (h : ∀ i : Fin m, chord z i ∈ H.edgeSet) :
    (m:ℝ) ≤ totalWeight H (price m f) := by
  have hsub : (univ : Finset (Fin m)).image (chord z) ⊆ H.edgeFinset := by
    intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact mem_edgeFinset.mpr (h i)
  calc
    _ = ∑ e ∈ (univ : Finset (Fin m)).image (chord z), price m f e := by
      rw [sum_image (chord_injective z).injOn]
      simp [price_chord]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => (price_pos e).le)

end LightEFTSpanners.VertexLower
