import SpannerExec.Scan
open Finset
namespace WA.Exec
variable {V : Type} [LinearOrder V] [Fintype V] {N : Network V} {F A : Ed V}
    {x y z : V} {Z : Finset V} {a : ℝ} {i k : ℕ}

/-- End-to-end guarantee for the actual return value, including trace and
the same power inequality as v5 Theorem 6. -/
theorem solve_spec (N : Network V) (S : Finset V) :
    let d := degree #S
    let F := initial N d
    let O := solve N S
    Initialized N.real F d ∧
    Legal N S F O.graph O.purchases ∧
    History N.real S F O.graph O.purchases.length ∧
    F ⊆ O.graph ∧ O.graph ⊆ N.E ∧
    Spans N.real O.graph (S ×ˢ S) (4*N.real.W) ∧
    Independent.Preserves N.real O.graph (S ×ˢ S) (4*N.real.W) ∧
    #(O.graph)^2 ≤ (14*Fintype.card V)^2 * #S ∧
    O.purchases.length ≤ #N.E - #F ∧
    O.purchases.length * d ≤ 6*Fintype.card V*#S := by
  intro d F O
  obtain ⟨init,light,price⟩ := initial_spec N d
  obtain ⟨trace,inc,sub,good⟩ := scan_spec (N := N) (F := F) light.1 (demands S)
    (fun _ h => (demands_iff.mp h : _ ∈ S ×ˢ S))
  have hist := trace.history
  have sp : Spans N.real O.graph (S ×ˢ S) (4*N.real.W) :=
    ⟨sub,fun p hp => good p (demands_iff.mpr hp)⟩
  refine ⟨init,trace,hist,inc,sub,sp,Independent.equivalent.mp sp,?_⟩
  obtain ⟨lo,hi⟩ := degree_bounds #S
  by_cases hd : d = 0
  · have ef : #F = 0 := Nat.eq_zero_of_le_zero (price.trans (by rw [hd]; simp))
    have es : S = ∅ := by
      change #S ≤ d^2 at lo
      rw [hd] at lo
      simpa using lo
    have eq : O = ⟨F,[]⟩ := by
      change scan N F (demands S) = _
      rw [es]
      simp [demands,scan]
    rw [eq]
    simp [ef]
  obtain ⟨cap,sz,paid⟩ := hist.budget light (Nat.pos_of_ne_zero hd) price lo
  refine ⟨(Nat.pow_le_pow_left sz 2).trans ?_,cap,paid⟩
  rw [mul_pow]
  exact (Nat.mul_le_mul_left _ hi).trans (by apply le_of_eq; ring)

theorem subset6 (N : Network V) (S : Finset V) :
    Spans N.real (solve N S).graph (S ×ˢ S) (4*N.real.W) ∧
      #((solve N S).graph)^2 ≤ (14*Fintype.card V)^2 * #S := by
  obtain ⟨_,_,_,_,_,sp,_,sz,_⟩ := solve_spec N S
  exact ⟨sp,sz⟩

/-- The executable distance comparison also holds for the computed output. -/
theorem returned_distance (N : Network V) (S : Finset V) (x y : V)
    (hx : x ∈ S) (hy : y ∈ S) :
    match shortest N N.E x y, shortest N (solve N S).graph x y with
    | none, none => True
    | some p, some r => p.cost ≤ r.cost ∧ r.cost ≤ p.cost + 4*N.peak
    | _, _ => False := by
  have sp := (subset6 N S).1
  have sub : (solve N S).graph ⊆ N.E := sp.1
  cases a : shortest N N.E x y with
  | none =>
    have b : shortest N (solve N S).graph x y = none :=
      (unreachable sub).mpr (by
        rintro ⟨_,w⟩
        exact (unreachable (Subset.refl _) |>.mp a) ⟨_,w.mono sub⟩)
    rw [b]
    exact True.intro
  | some p =>
    obtain ⟨_,q⟩ := sound (Subset.refl _) a
    have ok := sp.2 (x,y) (mem_product.mpr ⟨hx,hy⟩) ⟨_,q.zero⟩
    obtain ⟨r,b,le⟩ := complete (N := N) ok
    rw [b]
    obtain ⟨_,t⟩ := sound sub b
    constructor
    · exact Rat.cast_le.mp ((exactDistance (Subset.refl _) a).2 _ |>.mp (t.zero.mono sub))
    · change (r.cost:ℝ) ≤ dist N.real x y + 4*(N.peak:ℝ) at le
      rw [← (original a).1] at le
      exact_mod_cast le


end WA.Exec
