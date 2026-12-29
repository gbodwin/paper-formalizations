import LengthExpander.RoundedCutBounds

/-! Exact scope of Definition 2.5 for decompositions, including free edges. -/
namespace LengthExpander
open Finset SimpleGraph
attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V]

def CanIncrease (G : SimpleGraph V) (U : Sym2 V → ℕ) (A : NodeWeight V) : Prop :=
  ∃ e ∈ G.edgeSet, 0 < weightSize A ∨ U e = 0

def NonzeroOnEdges (G : SimpleGraph V) (C : EdgeLength V) : Prop :=
  ∃ e ∈ G.edgeSet, 0 < C e

theorem nonzero_necessary {G : SimpleGraph V} {U : Sym2 V → ℕ}
    {A : NodeWeight V} {C : EdgeLength V} {B : ℝ}
    (hc : ∀ e, 0 ≤ C e) (hb : cutCost G U C ≤ B * (weightSize A:ℝ))
    (hne : NonzeroOnEdges G C) : CanIncrease G U A := by
  classical
  obtain ⟨e,he,hpos⟩ := hne
  refine ⟨e,he,?_⟩
  by_cases hN : 0 < weightSize A
  · exact .inl hN
  right
  have hz : weightSize A = 0 := Nat.eq_zero_of_not_pos hN
  simp [hz] at hb
  have hle : (U e:ℝ) * C e ≤ cutCost G U C := by
    apply single_le_sum (f := fun x => (U x:ℝ) * C x)
      (fun x _ => mul_nonneg (Nat.cast_nonneg _) (hc x))
    simpa using he
  by_contra hu
  exact (not_lt_of_ge (hle.trans hb))
    (mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hu) hpos)

/-- First pay for one strictly positive increase. Solve on the resulting
lengths. Expansion need not be monotone under length increases. -/
theorem nonzero_from_uniform (G : SimpleGraph V) (U : Sym2 V → ℕ)
    (A : NodeWeight V) (w : EdgeLength V) (h s φ κ δ : ℝ)
    (hφ : 0 < φ) (hδ : 0 < δ) (can : CanIncrease G U A)
    (sol : ∀ w', ∃ C, IsDecomposition G U w' A h s φ κ C) :
    ∃ C, NonzeroOnEdges G C ∧ IsDecomposition G U w A h s φ (κ+δ) C := by
  classical
  obtain ⟨e,he,hcase⟩ := can
  obtain ⟨x,hx,hprice⟩ : ∃ x : ℝ, 0 < x ∧ (U e:ℝ)*x ≤ δ*φ*(weightSize A:ℝ) := by
    rcases hcase with hN | hz
    · refine ⟨δ*φ*(weightSize A:ℝ)/((U e:ℝ)+1),by positivity,?_⟩
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by positivity : (0:ℝ) < (U e:ℝ)+1)).mpr
      linarith [show 0 < δ*φ*(weightSize A:ℝ) by positivity]
    · exact ⟨1,one_pos,by rw [hz,Nat.cast_zero,zero_mul]; positivity⟩
  let D : EdgeLength V := fun f => if e = f then x else 0
  have hd : ∀ f, 0 ≤ D f := fun f => by unfold D; split <;> simp [hx.le]
  have hdCost : cutCost G U D ≤ δ*φ*(weightSize A:ℝ) := by
    have he' : e ∈ G.edgeFinset := by simpa using he
    simpa [cutCost,D,mul_ite,he'] using hprice
  obtain ⟨C,hC,hcost,hExp⟩ := sol (applyCut w D (h*s))
  refine ⟨fun f => D f + C f,⟨e,he,add_pos_of_pos_of_nonneg (by simpa [D] using hx) (hC e)⟩,
    fun f => add_nonneg (hd f) (hC f),?_,?_⟩
  · rw [cutCost_add]
    linarith
  · have hw : applyCut w (fun f => D f + C f) (h*s) =
        applyCut (applyCut w D (h*s)) C (h*s) := by
      funext f
      unfold applyCut
      ring
    rwa [hw]

/-- Any positive extra slack suffices. The added cost is zero at zero mass. -/
theorem rounded_nonzero_iff (G : SimpleGraph V) (U : Sym2 V → ℕ)
    (A : NodeWeight V) (w : EdgeLength V) (h s φ δ : ℝ)
    (hh : 0 ≤ h) (hs : 2 ≤ s) (hφ : 0 < φ) (hδ : 0 < δ) :
    (∃ C, NonzeroOnEdges G C ∧ IsDecomposition G U w A h s φ
      (8*(evenThreshold s:ℝ)*(2*(weightSize A:ℝ))^(2/(evenThreshold s:ℝ))+δ) C)
      ↔ CanIncrease G U A := by
  constructor
  · rintro ⟨C,hn,hC,hb,_⟩
    exact nonzero_necessary hC hb hn
  · intro can
    exact nonzero_from_uniform G U A w h s φ _ δ hφ hδ can
      (fun w' => rounded_decomposition G U A w' h s φ hh hs hφ.le)

/-- Positive volume at an input slack at least one forces a nonzero
increase on a genuine edge. This also applies to sparse steps. -/
theorem volume_nonzero_on_edges {G : SimpleGraph V} {A : NodeWeight V}
    {C w : EdgeLength V} {h s : ℝ} (hc : ∀ e, 0 ≤ C e)
    (hh : 0 ≤ h) (hs : 1 ≤ s) (hv : 0 < demandVolume G w C A h s) :
    NonzeroOnEdges G C := by
  by_contra hn
  have hz : ∀ u v, G.Adj u v → C s(u,v) = 0 := by
    intro u v huv
    exact le_antisymm (le_of_not_gt fun h' => hn ⟨s(u,v),huv,h'⟩) (hc _)
  have hsame : ∀ {u v} (p : G.Walk u v),
      walkLength (applyCut w C (h*s)) p = walkLength w p := by
    intro u v p
    induction p with
    | nil => simp
    | @cons u x v hux p ihp =>
      rw [walkLength_cons,walkLength_cons,ihp]
      simp [applyCut,hz u x hux]
  obtain ⟨D,hD,hsz⟩ := exists_volume_witness G w C A h s
  obtain ⟨u,v,hp⟩ := positive_demand_has_pair (D := D) (by rw [hsz]; exact hv)
  obtain ⟨p,hnear⟩ := hD.2.1 u v hp
  have hfar := hD.2.2 u v hp p
  rw [hsame] at hfar
  exact (not_lt_of_ge (hnear.trans (le_mul_of_one_le_right hh hs))) hfar

theorem union_nonzero_on_edges (G : SimpleGraph V) (A : NodeWeight V)
    (h s : ℝ) (w : EdgeLength V) (Cs : List (EdgeLength V))
    (hc : NonnegativeCuts Cs) (hh : 0 ≤ h) (hs : 2 ≤ s)
    (hv : 0 < sequenceVolume G A h s w Cs) : NonzeroOnEdges G (realUnionCut Cs s) := by
  suffices H : NonzeroOnEdges G (totalCut Cs) by
    obtain ⟨e,he,hpos⟩ := H
    exact ⟨e,he,mul_pos (lt_of_lt_of_le one_pos (rescaling_ge_one hs)) hpos⟩
  induction Cs generalizing w with
  | nil => simp [sequenceVolume] at hv
  | cons C Cs ih =>
    have htail : NonnegativeCuts Cs := fun D hD => hc D (by simp [hD])
    have hhead := hc C (by simp)
    rw [sequenceVolume] at hv
    by_cases hvol : 0 < demandVolume G w C A h s
    · obtain ⟨e,he,hpos⟩ := volume_nonzero_on_edges hhead hh (by linarith) hvol
      exact ⟨e,he,add_pos_of_pos_of_nonneg hpos (nonnegativeCuts_total htail e)⟩
    · obtain ⟨e,he,hpos⟩ := ih (applyCut w C (h*s)) htail (by omega)
      exact ⟨e,he,add_pos_of_nonneg_of_pos (hhead e) hpos⟩

end LengthExpander
