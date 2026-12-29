import PathDiscrepancy.Normalized
import PathDiscrepancy.Partial
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators

/-! Definitions 1.3–1.4. Attained min over signs and max over all subsets
of the given finite columns. The row set is an independent fixed parameter. -/
namespace PathDiscrepancy.FiniteMatrix
open Finset
variable {I V : Type*}

theorem realized (f : (V → Bool) → ℕ) : ∃ t, ∃ c, f c = t :=
  ⟨_,fun _ => true,rfl⟩

noncomputable def minimum (f : (V → Bool) → ℕ) : ℕ := by
  classical
  exact Nat.find (realized f)

theorem minimizer (f : (V → Bool) → ℕ) : ∃ c, f c = minimum f := by
  classical
  exact Nat.find_spec (realized f)

theorem minimum_le (f : (V → Bool) → ℕ) (c : V → Bool) : minimum f ≤ f c := by
  classical
  exact Nat.find_min' (realized f) ⟨c,rfl⟩

noncomputable def hereditary (S : Finset V) (d : Finset V → ℕ) : ℕ :=
  S.powerset.sup d

theorem hereditary_le {S : Finset V} {d : Finset V → ℕ} {k : ℕ} :
    hereditary S d ≤ k ↔ ∀ Y ⊆ S, d Y ≤ k := by
  simp only [hereditary,Finset.sup_le_iff,mem_powerset]

theorem worst (S : Finset V) (d : Finset V → ℕ) :
    ∃ Y ⊆ S, d Y = hereditary S d := by
  obtain ⟨Y,hy,h⟩ := exists_max_image S.powerset d ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  exact ⟨Y,mem_powerset.mp hy,le_antisymm (le_sup hy)
    (hereditary_le.mpr (fun Z sub => h Z (mem_powerset.mpr sub)))⟩

variable [DecidableEq V] (P : Finset I) (row : I → Finset V)

def peak (Y : Finset V) (c : V → Bool) :=
  P.sup (fun i => (linearAnswer Y (row i) c).natAbs)

noncomputable def disc (Y : Finset V) := minimum (peak P row Y)
noncomputable def mass (Y : Finset V) := minimum (RMS.squares P row Y)

theorem disc_iff (Y : Finset V) (k : ℕ) : disc P row Y ≤ k ↔ colorable P row Y k := by
  constructor
  · intro small
    obtain ⟨c,hc⟩ := minimizer (peak P row Y)
    exact ⟨c,Finset.sup_le_iff.mp (show peak P row Y c ≤ k from hc.le.trans small)⟩
  rintro ⟨c,hc⟩
  exact (minimum_le (peak P row Y) c).trans (Finset.sup_le_iff.mpr hc)

theorem mass_le (Y : Finset V) : mass P row Y ≤ P.card * disc P row Y ^ 2 := by
  obtain ⟨c,hc⟩ := (disc_iff P row Y _).mp le_rfl
  exact (minimum_le (RMS.squares P row Y) c).trans
    (RMS.upper fun i hi => Nat.pow_le_pow_left (hc i hi) _)

theorem normalized_le (S : Finset V) :
    hereditary S (mass P row) ≤ P.card * hereditary S (disc P row) ^ 2 := by
  apply hereditary_le.mpr
  intro Y sub
  exact (mass_le P row Y).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (le_sup (f := disc P row) (mem_powerset.mpr sub)) _))

theorem lower_iff (S : Finset V) (n B : ℕ) :
    RMS.Lower P S row n B ↔
    0 < P.card ∧ n * P.card^2 ≤ B * (hereditary S (mass P row))^2 := by
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨Y,sub,h⟩
    obtain ⟨c,hc⟩ := minimizer (RMS.squares P row Y)
    have m : RMS.squares P row Y c ≤ hereditary S (mass P row) :=
      hc.le.trans (le_sup (f := mass P row) (mem_powerset.mpr sub))
    exact (h c).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left m _))
  intro bound
  obtain ⟨Y,sub,w⟩ := worst S (mass P row)
  rw [← w] at bound
  exact ⟨Y,sub,fun c => bound.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (minimum_le (RMS.squares P row Y) c) _))⟩

end PathDiscrepancy.FiniteMatrix
