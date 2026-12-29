import GreedyShortcuts.ChainReferenceExecutable
import GreedyShortcuts.ChainReferenceOutput
import GreedyShortcuts.RawExecutableShortcuts

/-! The fixed-reference algorithm on raw Boolean DAG adjacency. It computes
the cover, four-hop preprocessing, incoming priorities, references, important
pairs, and greedy choices from the input. -/
namespace GreedyShortcuts.RawReferenceShortcuts

open Finset DirectedPaths CanonicalSegments ChainFixedReference
open LinearDistancePreservers.ConsistentTiebreaking

variable {n : ℕ}

def output (edge : Fin n → Fin n → Bool) (hG : Acyclic (fun u v => edge u v = true))
    (r : ℕ) : Finset (Fin n × Fin n) :=
  let T := RawExecutableShortcuts.data edge hG r
  T.base ∪ ChainReferenceExecutable.output T edge r

theorem output_spec (edge : Fin n → Fin n → Bool) (hG : Acyclic (fun u v => edge u v = true))
    (r : ℕ) (hr : 4 ≤ r) (hn : n ≤ r^3) :
    let G := fun u v => edge u v = true
    let H := output edge hG r
    H ⊆ candidates G ∧ H.card ≤ (6*PathFour.height r+257)*n+2 ∧
      ∀ s t, Reachable G s t → hopDist (augment G H) s t ≤ 7*r+2 := by
  let G := fun u v => edge u v = true
  let T := RawExecutableShortcuts.data edge hG r
  let P := ChainComputedReference.priorities T
  let R := ChainReferenceExecutable.argminTrace T edge (fun _ _ => Iff.rfl) r hr
  have hcover := ComputedChainPacking.context_cover G hG edge (fun _ _ => Iff.rfl) r (by omega)
  have hstop := ArgminTrace.stopped_after_budget T P hr R
  have h := ArgminTrace.output_bounds T P hr hcover R (budget T r) hstop
  have hcount : Fintype.card (Fin (ComputedChainPacking.lists edge r).length) ≤ r^2 := by
    rw [Fintype.card_fin]
    have hc := ComputedChainPacking.chain_count G hG edge (fun _ _ => Iff.rfl) r
    exact Nat.le_of_mul_le_mul_right (by nlinarith) (by omega : 0 < r)
  have hb := budget_le_of_chain_count T r (by omega) hcount
  have heq : output edge hG r = T.base ∪ R.edges (budget T r) := by
    change T.base ∪ ChainReferenceExecutable.output T edge r = _
    rw [ChainReferenceExecutable.output_eq_budget_state T edge (fun _ _ => Iff.rfl) r]
    rfl
  dsimp only
  rw [heq]
  refine ⟨h.1, ?_, ?_⟩
  · have hc := h.2.1
    change (T.base ∪ R.edges (budget T r)).card ≤
      (6*PathFour.computedHeight r+1)*Fintype.card (Fin n)+budget T r at hc
    rw [PathFour.computedHeight_eq] at hc
    simp only [Fintype.card_fin] at hc hb
    calc
      _ ≤ (6*PathFour.height r+1)*n + budget T r := hc
      _ ≤ (6*PathFour.height r+1)*n + (256*n+2) := Nat.add_le_add_left hb _
      _ = _ := by ring
  · intro s t hst
    obtain ⟨p, hp, hl⟩ := h.2.2 s t hst
    exact (hopDist_le_walk _ p hp).trans (by omega)

private def radii (n : ℕ) : Finset ℕ :=
  (range (max 4 n+1)).filter fun r => 4 ≤ r ∧ n ≤ r^3

private theorem upper_mem_radii (n : ℕ) : max 4 n ∈ radii n := by
  have hn : n ≤ (max 4 n)^3 := (le_max_right _ _).trans (le_self_pow (by omega) (by decide))
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_self _), le_max_left _ _, hn⟩

/-- Search the bounded range for the least integer cutoff. -/
def radius (n : ℕ) : ℕ := (radii n).min' ⟨_, upper_mem_radii n⟩

theorem radius_eq (n : ℕ) : radius n = UniformChainPacking.referenceRadius n := by
  apply le_antisymm
  · apply Finset.min'_le
    have hr := UniformChainPacking.referenceRadius_spec n
    have hl := (UniformChainPacking.referenceRadius_le_iff n _).mpr
      (mem_filter.mp (upper_mem_radii n)).2
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hl), hr⟩
  · apply (UniformChainPacking.referenceRadius_le_iff n _).mpr
    exact (mem_filter.mp (Finset.min'_mem (radii n) ⟨_, upper_mem_radii n⟩)).2

def defaultOutput (edge : Fin n → Fin n → Bool) (hG : Acyclic (fun u v => edge u v = true)) :
    Finset (Fin n × Fin n) := output edge hG (radius n)

/-- Finite bounds on the actual computable output, including the empty graph. -/
theorem defaultOutput_spec (edge : Fin n → Fin n → Bool) (hG : Acyclic (fun u v => edge u v = true)) :
    let G := fun u v => edge u v = true
    let H := defaultOutput edge hG
    H ⊆ candidates G ∧ H.card ≤ (6*PathFour.height (radius n)+257)*n+2 ∧
      ∀ s t, Reachable G s t → hopDist (augment G H) s t ≤ 7*radius n+2 := by
  have hr : 4 ≤ radius n ∧ n ≤ (radius n)^3 := by
    rw [radius_eq]
    exact UniformChainPacking.referenceRadius_spec n
  exact output_spec edge hG _ hr.1 hr.2

theorem defaultOutput_reachable_iff (edge : Fin n → Fin n → Bool)
    (hG : Acyclic (fun u v => edge u v = true)) (s t : Fin n) :
    let G := fun u v => edge u v = true
    Reachable (augment G (defaultOutput edge hG)) s t ↔ Reachable G s t :=
  reachable_augment_iff _ _ (defaultOutput_spec edge hG).1 s t

theorem defaultOutput_card_le (edge : Fin n → Fin n → Bool)
    (hG : Acyclic (fun u v => edge u v = true)) (hn : 4 ≤ n) :
    (defaultOutput edge hG).card ≤ (6*PathFour.height n+257)*n+2 := by
  have hrn : radius n ≤ n := by
    rw [radius_eq]
    exact (UniformChainPacking.referenceRadius_le_iff n n).mpr
      ⟨hn, le_self_pow (by omega) (by decide)⟩
  have hh := PathFour.height_min (hrn.trans (PathFour.height_spec n))
  have hc := (defaultOutput_spec edge hG).2.1
  exact hc.trans (by gcongr)

theorem defaultOutput_hop_cube_le (edge : Fin n → Fin n → Bool)
    (hG : Acyclic (fun u v => edge u v = true)) {s t : Fin n}
    (hst : Reachable (fun u v => edge u v = true) s t) :
    (hopDist (augment (fun u v => edge u v = true) (defaultOutput edge hG)) s t)^3 ≤ 32768*n := by
  have hn := s.isLt
  have hr : 4 ≤ radius n := by rw [radius_eq]; exact (UniformChainPacking.referenceRadius_spec n).1
  have hrc : (radius n)^3 ≤ 64*n := by
    rw [radius_eq]
    exact UniformChainPacking.referenceRadius_power_le n (by omega)
  have h := (defaultOutput_spec edge hG).2.2 s t hst
  have hb := h.trans (by omega : 7*radius n+2 ≤ 8*radius n)
  have hp := Nat.pow_le_pow_left hb 3
  rw [mul_pow] at hp
  exact hp.trans (by nlinarith)

end GreedyShortcuts.RawReferenceShortcuts
