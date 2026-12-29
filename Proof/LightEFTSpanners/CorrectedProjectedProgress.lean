import LightEFTSpanners.CorrectedResidualSupport

/-! Half-variable progress for uniform relative survivable network
design. Extremality is required only of the edge vector in the
projection, and there is no half-variable premise on the optimizer. -/
namespace LightEFTSpanners.HalfSupport
open SimpleGraph Finset SeedRounding Raw Flow
attribute [local instance] Classical.propDecidable
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {F : Finset (Key n)} {x : Key n → ℚ}

theorem projected_progress (hf : F ⊆ G.edgeFinset) (hx : Feasible (cuts G) k F x)
    (hv : Extreme (Feasible (cuts G) k F) x) (hn : ¬ Covers (cuts G) k F) :
    ∃ e ∈ G.edgeFinset, e ∉ F ∧ 1 ≤ 2*x e := by
  by_contra hno
  let D := active G F x
  let v := readOn D x
  have ha (i : D) : 0 < v i ∧ v i < 1 := by
    obtain ⟨he,hne,hp⟩ := mem_filter.mp i.property
    have hh : 2*x i.val < 1 := lt_of_not_ge fun hh => hno ⟨i.val,he,hne,hh⟩
    exact ⟨hp,show x i.val < 1 by linarith⟩
  have hr := reaches_full hf hx (fun i => (ha i).2)
  have hs := separates_of_extreme ha hr (extreme_active hf hx hv)
  have hu := uncross_tight (fixed_cost F) (fun i => (ha i).1) hr
  have hi : ∀ S ∈ family (src D) (dst D) (purchased F) k v,
      Integral (row (src D) (dst D) v S) := by
    intro S hS
    have ht := (mem_family.mp hS).2
    rw [show row (src D) (dst D) v S = (k:ℚ) - purchased F S from by linarith]
    exact integral_sub ⟨(k:ℤ),by simp⟩ (integral_cost F S)
  have : Nonempty ↥D := active_nonempty hf hx hn
  obtain ⟨i,hh⟩ := half_of_uncross hu hs hi (fun _ hS => (mem_family.mp hS).1)
    (fun j => (ha j).1)
  exact hno ⟨i.val,(mem_filter.mp i.property).1,(mem_filter.mp i.property).2.1,hh⟩

noncomputable def edgeSetOf (G : SimpleGraph (Fin n)) := G.edgeFinset

variable [DecidableRel G.Adj] {w : Key n → ℚ}
  {solve : Finset (Key n) → Key n → ℚ}

/-- Optimize the compact flow LP with an extreme projected solution. -/
structure ProjectedOptimum (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ)
    (w : Key n → ℚ) (solve : Finset (Key n) → Key n → ℚ) : Prop where
  feasible : ∀ F ⊆ G.edgeFinset, ∃ y, Compact G k F (solve F) y
  minimum : ∀ F ⊆ G.edgeFinset, ∀ x y, Compact G k F x y →
    remaining G.edgeFinset F w (solve F) ≤ remaining G.edgeFinset F w x
  vertex : ∀ F ⊆ G.edgeFinset, Extreme (fun x => ∃ y, Compact G k F x y) (solve F)

theorem solver_of_projection (h : ProjectedOptimum G k w solve) :
    SolverSpec G.edgeFinset (cuts G) k w solve := by
  have hf : ∀ F ⊆ G.edgeFinset, Feasible (cuts G) k F (solve F) :=
    fun F hF => (compact_iff G k F _).mpr (h.feasible F hF)
  refine ⟨hf,?_,?_⟩
  · intro F hF y hy
    obtain ⟨z,hz⟩ := (compact_iff G k F _).mp hy
    exact h.minimum F hF y z hz
  · intro F hF
    have hf' := hf F hF
    have he : G.edgeFinset = edgeSetOf G := by
      ext e
      simp only [edgeSetOf,mem_edgeFinset]
    rw [he] at hF ⊢
    refine projected_progress hF hf' ?_
    intro y z hy hz
    rw [← he] at hF
    exact h.vertex F hF y z ((compact_iff G k F _).mp hy) ((compact_iff G k F _).mp hz)

end LightEFTSpanners.HalfSupport
