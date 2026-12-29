import Optimal
namespace MLWAS.Continuous.Original
open Finset
open scoped Classical
noncomputable section
variable {E V : Type} {P : Problem E} {L : ℕ} {A : ℕ → Finset E}

abbrev Table (P : Problem E) (L : ℕ) := Fin L → ↥P.edges.powerset

def read (T : Table P L) (i : ℕ) := if h : i < L then (T ⟨i,h⟩).val else ∅

theorem search_size (P : Problem E) (L : ℕ) :
    Fintype.card (Table P L) = 2^(P.edges.card * L) := by
  rw [Fintype.card_fun,Fintype.card_coe,card_powerset,Fintype.card_fin,pow_mul]

theorem encode (ok : Feasible P L A) :
    ∃ T : Table P L, Feasible P L (read T) ∧ cost L (read T) = cost L A := by
  let T : Table P L := fun i => ⟨A i,mem_powerset.mpr (ok.1 _ i.isLt).1⟩
  have eq : ∀ i < L, read T i = A i := by
    intro i h
    rw [read,dite_eq_left h]
  refine ⟨T,⟨fun i h => ?_,fun i j ij hj => ?_⟩,?_⟩
  · rw [eq i h]; exact ok.1 i h
  · rw [eq j hj,eq i (ij.trans_lt hj)]; exact ok.2 i j ij hj
  exact sum_congr rfl fun i h => congrArg Finset.card (eq i (mem_range.mp h))

def candidates (P : Problem E) (L : ℕ) :=
  (univ : Finset (Table P L)).filter fun T => Feasible P L (read T)

theorem finite_opt (P : Problem E) (L : ℕ) :
    ∃ T ∈ candidates P L, cost L (read T) = Opt P L ∧
      ∀ U ∈ candidates P L, cost L (read T) ≤ cost L (read U) := by
  obtain ⟨_,h,e⟩ := optimum P L
  obtain ⟨t,o,b⟩ := encode h
  refine ⟨t,mem_filter.mpr ⟨mem_univ _,o⟩,b.trans e,fun _ m => ?_⟩
  rw [b,e]
  exact minimal (mem_filter.mp m).2

/-- The parameter trials end at the last positive floor, including d=1. -/
def trials (d : ℕ) := if d = 0 then 0 else Nat.log 2 d + 1
def param (d i : ℕ) := d / (2^i)

theorem trial_iff (d i : ℕ) : i < trials d ↔ 0 < param d i := by
  by_cases z : d = 0
  · simp [z,trials,param]
  rw [trials,ite_eq_right z,Nat.lt_succ_iff,Nat.le_log_iff_pow_le (by decide) z]
  exact ⟨fun b => Nat.div_pos b (by positivity),fun b =>
    le_of_not_gt fun h => b.ne' (Nat.div_eq_of_lt h)⟩

theorem best (d : ℕ) (hd : 0 < d) (A : ℕ → ℕ → Finset E)
    (ok : ∀ i < trials d, Feasible P L (A (param d i))) (time : ℕ → ℕ)
    (bound : ℕ) (per : ∀ i < trials d, time (param d i) ≤ bound) :
    (∃ i < trials d, Feasible P L (A (param d i)) ∧
      cost L (A (param d i)) ≤ cost L (A d) ∧
      ∀ j < trials d, cost L (A (param d i)) ≤ cost L (A (param d j))) ∧
      (∑ i ∈ range (trials d), time (param d i)) ≤ (Nat.log 2 d+1)*bound := by
  have h : 0 ∈ range (trials d) := mem_range.mpr ((trial_iff ..).mpr (by simpa [param]))
  obtain ⟨i,hi,b⟩ := exists_min_image _ (fun i => cost L (A (param d i))) ⟨_,h⟩
  refine ⟨⟨_,mem_range.mp hi,ok _ (mem_range.mp hi),?_,fun _ hj => b _ (mem_range.mpr hj)⟩,?_⟩
  · simpa [param] using b _ h
  apply le_trans (sum_le_card_nsmul _ _ bound (fun _ h => per _ (mem_range.mp h)))
  simp [trials,hd.ne']

end
end MLWAS.Continuous.Original
