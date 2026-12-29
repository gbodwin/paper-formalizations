import PathDiscrepancy.LineRatio
import Mathlib.Data.Fintype.Sets

namespace PathDiscrepancy.PointLine
open Finset
universe u v
variable {V : Type u} {I : Type v} [DecidableEq V] {P : Finset I} {S : Finset V}
  {row : I → Finset V} {d C : ℕ}

def restrict (Y : Finset V) (row : I → Finset V) (i : I) : Finset Y :=
  univ.filter fun x => x.val ∈ row i

theorem restricted_mass (P : Finset I) (row : I → Finset V)
    (Y : Finset V) (b : Y → Bool) :
    ∃ c : V → Bool, RMS.squares P (restrict Y row) univ b = RMS.squares P row Y c := by
  let c : V → Bool := fun x => if h : x ∈ Y then b ⟨x,h⟩ else false
  have eq : (univ : Finset Y).image Subtype.val = Y := by
    ext x
    exact ⟨fun hx => by
      obtain ⟨z,_,rfl⟩ := mem_image.mp hx
      exact z.property,fun hx => mem_image.mpr ⟨⟨x,hx⟩,mem_univ _,rfl⟩⟩
  refine ⟨c,sum_congr rfl fun i _ => ?_⟩
  have test : linearAnswer Y (row i) c = linearAnswer univ (restrict Y row i) b := by
    rw [linearAnswer,linearAnswer]
    conv_lhs => rw [← eq,sum_image Subtype.val_injective.injOn]
    exact sum_congr rfl fun x _ => by simp [incidence,restrict,c,x.property]
  rw [test]

theorem Regular.both {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (h : Regular P S row d C) (ext : RMS.LarsenSpectral.{u,v,_} R)
    (pos : 0 < P.card) (len : 0 < d) :
    ∃ Y ⊆ S, (∀ c, P.card^4 ≤ loss C * (RMS.squares P row Y c)^3) ∧
      ∀ b : Y → Bool, P.card^4 ≤ loss C * (RMS.squares P (restrict Y row) univ b)^3 := by
  obtain ⟨Y,sub,low⟩ := h.hereditary ext pos len
  refine ⟨Y,sub,low,fun b => ?_⟩
  obtain ⟨c,eq⟩ := restricted_mass P row Y b
  rw [eq]
  exact low c

end PathDiscrepancy.PointLine
