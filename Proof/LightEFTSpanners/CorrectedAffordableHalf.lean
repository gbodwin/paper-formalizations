import LightEFTSpanners.CorrectedRationalVertex

/-! A positive answer about an affordable half edge can replace a
vertex-producing LP solver. An integral comparator is never needed
by the decision procedure. -/
namespace LightEFTSpanners.RationalVertex
open Finset HalfSupport SeedRounding
variable {A : Type*} [DecidableEq A]

abbrev Rows (C : Set (Finset A)) := A ⊕ A ⊕ {D : Finset A // D ∈ C}

def residual (C : Set (Finset A)) (k : ℕ) (F : Finset A) :
    Rows C → (A → ℚ) → ℚ
  | .inl e, x => x e
  | .inr (.inl e), x => 1-x e
  | .inr (.inr D), x => (∑ e ∈ D.val, fraction F x e) - (min k D.val.card:ℕ)

variable {C : Set (Finset A)} {k : ℕ} {E F : Finset A} {x : A → ℚ}

theorem system_eq (C : Set (Finset A)) (k : ℕ) (F : Finset A) :
    Satisfies (residual C k F) = Feasible C k F := by
  funext y
  apply propext
  constructor
  · intro h
    exact ⟨fun e => ⟨h (.inl e),sub_nonneg.mp (h (.inr (.inl e)))⟩,
      fun D hd => sub_nonneg.mp (h (.inr (.inr ⟨D,hd⟩)))⟩
  · rintro ⟨hb,hc⟩ (e|e|D)
    · exact (hb e).1
    · exact sub_nonneg.mpr (hb e).2
    · exact sub_nonneg.mpr (hc _ D.property)

theorem affine_rows (C : Set (Finset A)) (k : ℕ) (F : Finset A)
    (i : Rows C) : LinearOnLines (residual C k F i) := by
  intro x y t
  rcases i with e|e|D
  · rfl
  · simp only [residual,line]
    ring
  · have hh : ∑ e ∈ D.val, fraction F (line x y t) e =
        (∑ e ∈ D.val, fraction F x e) +
          t*((∑ e ∈ D.val, fraction F y e) - ∑ e ∈ D.val, fraction F x e) := by
      rw [← sum_sub_distrib,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun e _ => ?_
      by_cases he : e ∈ F <;> simp [fraction,line,he]
    simp only [residual,hh]
    ring

theorem affine_cost (E F : Finset A) (w : A → ℚ) :
    LinearOnLines (remaining E F w) := by
  intro x y t
  unfold remaining
  rw [← sum_sub_distrib,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases he : e ∈ F <;> simp [he,line]
  ring

theorem affordable_vertex [Fintype A] (hx : Feasible C k F x)
    (E : Finset A) (w : A → ℚ) :
    ∃ v, Feasible C k F v ∧ remaining E F w v ≤ remaining E F w x ∧
      Extreme (Feasible C k F) v := by
  classical
  have hb (x y : A → ℚ) (hn : x ≠ y) :
      ∃ i, residual C k F i y < residual C k F i x := by
    obtain ⟨a,h⟩ := Function.ne_iff.mp hn
    rcases lt_or_gt_of_ne h with hl|hl
    · exact ⟨.inr (.inl a),sub_lt_sub_left hl _⟩
    · exact ⟨.inl a,hl⟩
  have hsys := system_eq C k F
  rw [← hsys] at hx ⊢
  exact vertex (affine_rows C k F) (affine_cost E F w) hb hx

open SimpleGraph Raw
attribute [local instance] Classical.propDecidable

theorem affordable_half {n : ℕ} {G : SimpleGraph (Fin n)} {F : Finset (Key n)}
    {x : Key n → ℚ} (hf : F ⊆ G.edgeFinset)
    (hx : Feasible (cuts G) k F x) (hn : ¬ Covers (cuts G) k F) (w : Key n → ℚ) :
    ∃ e ∈ G.edgeFinset, e ∉ F ∧ ∃ v, Feasible (cuts G) k F v ∧
      1 ≤ 2*v e ∧ remaining G.edgeFinset F w v ≤ remaining G.edgeFinset F w x := by
  obtain ⟨v,hv,hc,he⟩ := affordable_vertex hx G.edgeFinset w
  obtain ⟨e,hm,hf',hh⟩ := projected_progress hf hv he hn
  exact ⟨e,hm,hf',v,hv,hh,hc⟩

end LightEFTSpanners.RationalVertex
