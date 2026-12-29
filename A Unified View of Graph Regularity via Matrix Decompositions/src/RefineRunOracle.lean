import RefineRunLabels

namespace GraphRegularity.RefineRun
open Algorithmic.Arithmetic
variable {V : Type}

theorem lift_injective : Function.Injective (lift (V:=V)) := by
  intro D E h
  funext p
  exact Rat.cast_injective (α:=ℝ) (congrFun h p)

theorem table_iff (M : Mat V) : RatVec M ↔ ∃ D : Table V, lift D = M := by
  constructor
  · intro h
    choose d hd using fun p => RingHom.mem_fieldRange.mp (h p)
    exact ⟨d,funext hd⟩
  · rintro ⟨D,rfl⟩ p
    exact RingHom.mem_fieldRange.mpr ⟨D p,rfl⟩

/-- Compatibility with a real-domain function imposes no further oracle
condition. The extension is used solely in correctness statements. -/
theorem compatible (q : Table V → Cut V) :
    ∃ Q : Mat V → Cut V, ∀ D, q D = Q (lift D) := by
  classical
  refine ⟨fun M => if h : RatVec M then q ((table_iff M).mp h).choose
    else q (fun _ => 0),fun D => ?_⟩
  dsimp only
  split
  next h => exact congrArg q (lift_injective (((table_iff (lift D)).mp h).choose_spec.symm))
  next h => exact False.elim (h ((table_iff _).mpr ⟨D,rfl⟩))

variable [Fintype V]
theorem rational_oracle (q : Table V → Cut V) (κ : ℕ)
    (h : ∀ D C, (readCut D C).1 ≤ (κ:ℚ) * (readCut D (q D)).1) :
    ∃ Q : Mat V → Cut V, (∀ D, q D = Q (lift D)) ∧ RationalGuarantee Q κ := by
  obtain ⟨Q,H⟩ := compatible q
  refine ⟨Q,H,fun M hm C => ?_⟩
  obtain ⟨D,rfl⟩ := (table_iff M).mp hm
  rw [← H,← read_eq,← read_eq]
  exact_mod_cast h D C

end GraphRegularity.RefineRun
