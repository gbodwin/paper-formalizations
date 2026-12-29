import Directed.LiftQuery
namespace Directed.Potential
open Height Poly Finset
variable {V : Type} [Fintype V] [LinearOrder V] {G : V → V → Prop} [DecidableRel G]
    {U : Finset V} {a b : V} {B : ℚ} {p : Plan V}

theorem Valid.project (h : Valid G U a b B p) : Paths G U a b B (price p.1) :=
  (exact_projection ..).mpr ⟨_,h.1,rfl⟩

theorem Valid.optimal (h : Valid G U a b B p) (u : V → ℚ) (t : Paths G U a b B u) :
    dot Emit.objective u ≤ dot Emit.objective (price p.1) := by
  obtain ⟨z,f,rfl⟩ := (exact_projection ..).mp t
  rw [← cost_eq,← cost_eq]
  exact Exact.opt h z f

omit [Fintype V] in
theorem cast_entry (r : Row V) (j : Col V) :
    ((matrix G U b r j : ℚ) : ℝ) = matrix G U b r j := by
  rcases r with (i|i|⟨i,k⟩|⟨⟩) <;> simp [matrix,atom,Maker.cond_cast]

omit [Fintype V] in
theorem cast_rhs (r : Row V) : ((rhs G a B r : ℚ) : ℝ) = rhs G a (B:ℝ) r := by
  rcases r with (i|i|⟨i,k⟩|⟨⟩) <;> simp [rhs,limit,Maker.cond_cast]

omit [Fintype V] [LinearOrder V] in
theorem cast_cost (j : Col V) : ((cost j : ℚ) : ℝ) = cost j := by
  cases j <;> simp [cost]

theorem Valid.real (h : Valid G U a b B p) :
    Feasible G U a b (B:ℝ) (Maker.lift p.1) ∧
    LP.Dual (matrix G U b) cost (Maker.lift p.2) ∧
    ∑ j, cost j * Maker.lift p.1 j = ∑ r, rhs G a (B:ℝ) r * Maker.lift p.2 r := by
  obtain ⟨⟨n,f⟩,⟨m,q⟩,e⟩ := h
  refine ⟨⟨fun j => Rat.cast_nonneg.mpr (n j),?_⟩,⟨fun i => Rat.cast_nonneg.mpr (m i),?_⟩,?_⟩
  · intro i
    simpa only [Fair.cast_sum,Rat.cast_mul,cast_entry,cast_rhs,Maker.lift]
      using (Rat.cast_le (K:=ℝ)).mpr (f i)
  · intro j
    simpa only [Fair.cast_sum,Rat.cast_mul,cast_entry,cast_cost,Maker.lift]
      using (Rat.cast_le (K:=ℝ)).mpr (q j)
  simpa only [dot,Fair.cast_sum,Rat.cast_mul,cast_cost,cast_rhs,Maker.lift]
    using congrArg (fun r : ℚ => (r:ℝ)) e

theorem Valid.paper (h : Valid G U a b B p) (hb : 0 ≤ B) :
    let w := Maker.lift (restore U (price p.1))
    Original G U a b (B:ℝ) w ∧
      ∀ y, Original G U a b (B:ℝ) y → ∑ i ∈ U, w i ≤ ∑ i ∈ U, y i := by
  have eq : Maker.lift (restore U (price p.1)) = restore U (price (Maker.lift p.1)) := by
    funext i; simp [Maker.lift,restore,price,Maker.cond_cast]
  rw [eq]
  obtain ⟨f,q,e⟩ := h.real
  have z := printed_min G U a b (B:ℝ) (Rat.cast_nonneg.mpr hb) f
    (fun _ t => (LP.weak t q).trans_eq e.symm)
  exact ⟨z.1,z.2.2⟩
end Directed.Potential
