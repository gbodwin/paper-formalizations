import LightEFTSpanners.CorrectedPackingRepresentatives
import LightEFTSpanners.EvenAdmissiblePair
import LightEFTSpanners.EvenCutRequirement

/-! Express a cut avoiding a low-degree center as the mass of
incident edge identities plus the boundary in the remaining core.
The formulas also cover loops at the center. -/
namespace LightEFTSpanners.Pack
open Finset HalfSupport EvenSplitting
variable {n : ℕ} {E : Type*} [DecidableEq E]
  {G : Net (Fin n) E} {D : Finset E} {z : Fin n}

def other (G : Net (Fin n) E) (z : Fin n) (e : E) :=
  if (G e).1 = z then (G e).2 else (G e).1

def far (G : Net (Fin n) E) (D : Finset E) (z : Fin n) (e : incident G D z) :=
  other G z e.val

def core (G : Net (Fin n) E) (D : Finset E) (z : Fin n) := D \ incident G D z

omit [DecidableEq E] in
theorem incident_end {e : E} (he : e ∈ incident G D z) :
    ((G e).1 = z ∧ (G e).2 = other G z e) ∨
    ((G e).2 = z ∧ (G e).1 = other G z e) := by
  have h := (mem_filter.mp he).2
  simp only [Across,Cross,mem_singleton] at h
  rcases h with ⟨ha,_⟩ | ⟨hb,ha⟩
  · exact Or.inl ⟨ha,by simp [other,ha]⟩
  · exact Or.inr ⟨hb,by simp [other,ha]⟩

omit [DecidableEq E] in
theorem incident_cross {e : E} (he : e ∈ incident G D z) (S : Finset (Fin n)) :
    Across G e S ↔ Cross S z (other G z e) := by
  rcases incident_end he with ⟨ha,hb⟩ | ⟨hb,ha⟩
  · simp only [Across,ha,hb]
  · simp only [Across,Cross,ha,hb,or_comm]

omit [DecidableEq E] in
theorem far_ne {e : E} (he : e ∈ incident G D z) : other G z e ≠ z := by
  have h := (incident_cross he {z}).mp (mem_filter.mp he).2
  simpa [Cross] using h

theorem core_erase (G : Net (Fin n) E) (D : Finset E) (z : Fin n) (S : Finset (Fin n)) :
    boundary G (core G D z) (S.erase z) = boundary G (core G D z) S := by
  ext e
  unfold boundary
  rw [mem_filter,mem_filter]
  apply and_congr_right
  intro he
  obtain ⟨hd,hn⟩ := mem_sdiff.mp he
  have h : ¬ Across G e {z} := fun h => hn (mem_filter.mpr ⟨hd,h⟩)
  simp only [Across,Cross,mem_singleton,mem_erase] at *
  grind

omit [DecidableEq E] in
theorem mass_incident (G : Net (Fin n) E) (D : Finset E) (z : Fin n) (S : Finset (Fin n)) :
    mass (far G D z) S = (boundary G (incident G D z) (S.erase z)).card := by
  rw [boundary_sum]
  unfold mass far
  rw [sum_coe_sort _ (fun e => if other G z e ∈ S then (1:ℤ) else 0)]
  push_cast
  refine sum_congr rfl fun e he => ?_
  have h : Across G e (S.erase z) ↔ other G z e ∈ S := by
    rw [incident_cross he]
    simp [Cross,far_ne he]
  simp [h]

theorem decomposition (G : Net (Fin n) E) (D : Finset E) (z : Fin n) (S : Finset (Fin n)) :
    ((boundary G D (S.erase z)).card:ℤ) =
      (boundary G (core G D z) S).card + mass (far G D z) S := by
  rw [mass_incident,← core_erase G D z S,← Nat.cast_add]
  simp only [boundary_sum,core]
  rw [sum_sdiff (show incident G D z ⊆ D from filter_subset _ _)]

end LightEFTSpanners.Pack
