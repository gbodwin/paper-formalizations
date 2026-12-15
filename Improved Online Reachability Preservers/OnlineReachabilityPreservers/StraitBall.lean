import OnlineReachabilityPreservers.StraitRoute

/-! Grow from a collection of incidences. A forbidden label cannot be
used as a step, even if its incident edges remain in the system. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Separator
open Finset
open scoped Classical
variable {n p d : ℕ} {E S : Finset (Fin p × Fin n)}
  {X : Finset (Fin n)} {I : Finset (Fin p)}

noncomputable def spread (E S : Finset (Fin p × Fin n))
    (X : Finset (Fin n)) (I : Finset (Fin p)) (d : ℕ) :=
  E.filter fun y => ∃ x ∈ S, Avoid E X I d x y

theorem spread_le (E S : Finset (Fin p × Fin n)) (X : Finset (Fin n)) (I : Finset (Fin p)) :
    Monotone (spread E S X I) := by
  intro i j ij y hy
  obtain ⟨on,x,hx,r⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨on,x,hx,r.extend ij⟩

theorem spread_base (sub : S ⊆ E) : S ⊆ spread E S X I d := by
  intro x hx
  exact mem_filter.mpr ⟨sub hx,x,hx,.stay (sub hx)⟩

theorem spread_split (E S : Finset (Fin p × Fin n)) (X : Finset (Fin n))
    (I : Finset (Fin p)) (d : ℕ) :
    let A := spread E S X I d
    let B := E \ spread E S X I (d+1)
    A.image Prod.snd ∩ B.image Prod.snd ⊆ X ∧ A.image Prod.fst ∩ B.image Prod.fst ⊆ I := by
  intro A B
  constructor
  · intro v h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (mem_inter.mp h).1
    obtain ⟨b,hb,eq⟩ := mem_image.mp (mem_inter.mp h).2
    obtain ⟨on,x,hx,u⟩ := mem_filter.mp ha
    obtain ⟨mem,far⟩ := mem_sdiff.mp hb
    by_contra missed
    have step : Avoid E X I 1 a b := ⟨_,_,_,.vert on mem eq.symm,le_rfl,by simp [missed],by simp⟩
    exact far (mem_filter.mpr ⟨mem,x,hx,u.join step⟩)
  intro i h
  obtain ⟨a,ha,rfl⟩ := mem_image.mp (mem_inter.mp h).1
  obtain ⟨b,hb,eq⟩ := mem_image.mp (mem_inter.mp h).2
  obtain ⟨on,x,hx,u⟩ := mem_filter.mp ha
  obtain ⟨mem,far⟩ := mem_sdiff.mp hb
  by_contra missed
  have step : Avoid E X I 1 a b := ⟨_,_,_,.path on mem eq.symm,le_rfl,by simp,by simp [missed]⟩
  exact far (mem_filter.mpr ⟨mem,x,hx,u.join step⟩)

end OnlineReachabilityPreservers.Comparison.Separator
