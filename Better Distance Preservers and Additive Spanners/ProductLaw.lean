import RandomRule
namespace Better.Noise
open MeasureTheory
variable {A V : Type*} [Fintype A] [Fintype V]

/-- Independent continuous coordinates, one copy for each unordered pair. -/
theorem product_uniform : uniform A =
    Measure.pi (fun _ : A => (volume : Measure ℝ).restrict (Set.Ioo 0 1)) := by
  classical
  exact Measure.restrict_pi_pi (fun _ : A => (volume : Measure ℝ)) (fun _ => Set.Ioo 0 1)

theorem simultaneous {δ : ℝ} (pos : 0 < δ) (tiny : δ*Fintype.card V < 1) :
    ∀ᵐ U ∂Measure.pi (fun _ : Sym2 V => (volume : Measure ℝ).restrict (Set.Ioo 0 1)),
      ∀ G : SimpleGraph V, (∀ x y, G.Reachable x y) →
      ∃ π : Scheme G, Consistent π ∧ (∀ p, Optimal (weight δ U) (π p).w) ∧
        ∀ p n (v : Walk (arcs G) p.1 p.2 n), Optimal (weight δ U) v →
          (π p).n = n ∧ ∀ i ≤ n, (π p).w.atV i = v.atV i := by
  rw [← product_uniform]
  exact generic_uniform.mono fun _ h G r => consistent_scheme G r ⟨pos,tiny,h.2,h.1⟩
end Better.Noise
