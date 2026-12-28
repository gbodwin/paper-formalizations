import RestorableShortestPaths.CoreSpanner

/-!
# Balancing center and overlay counts (Theorem 33)

Write A = 2^f. Pick the largest integer σ with σ^(A+1) ≤ n. The
subset-preserver bound then gives σ|E(J)| ≤ 4·factor(f)·n². After adding
the cluster edges, raising to A+1 yields the exponent (2A+1)/(A+1).
The empty graph is included separately.
-/

namespace RestorableShortestPaths

namespace Cluster

private theorem root_scale {n A : Nat} (hn : 0 < n) :
    ∃ σ, 0 < σ ∧ σ ≤ n ∧ σ ^ (A+1) ≤ n ∧ n < (σ+1) ^ (A+1) := by
  have hex : ∃ c : Nat, n < c ^ (A+1) :=
    ⟨n+1,Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_self_pow (Nat.succ_ne_zero _) _)⟩
  have h := Nat.find_spec hex
  have hgt : 1 < Nat.find hex := by
    by_contra! hle
    have := Nat.pow_le_pow_left hle (A+1)
    rw [Nat.one_pow] at this
    omega
  have hle : (Nat.find hex - 1) ^ (A+1) ≤ n :=
    Nat.le_of_not_lt (Nat.find_min hex (by omega))
  exact ⟨Nat.find hex - 1,by omega,
    (Nat.le_self_pow (Nat.succ_ne_zero _) _).trans hle,hle,
    by rwa [Nat.sub_add_cancel (by omega)]⟩

private theorem scaled_subset {A n σ M K : Nat} (hA : 0 < A)
    (hbound : M ^ A ≤ K ^ A * n ^ (2 * A - 1) * σ) (hσ : σ ^ (A+1) ≤ n) :
    σ * M ≤ K * n ^ 2 := by
  have hpow : (σ * M) ^ A ≤ (K * n ^ 2) ^ A := by
    rw [Nat.mul_pow,Nat.mul_pow K,← Nat.pow_mul]
    calc
      _ ≤ σ ^ A * (K ^ A * n ^ (2 * A - 1) * σ) := Nat.mul_le_mul_left _ hbound
      _ = K ^ A * n ^ (2 * A - 1) * σ ^ (A+1) := by rw [Nat.pow_succ]; ring
      _ ≤ K ^ A * n ^ (2 * A - 1) * n := Nat.mul_le_mul_left _ hσ
      _ = _ := by
        rw [Nat.mul_assoc,← Nat.pow_succ,show (2*A-1).succ = 2*A by omega]
  exact Nat.le_of_not_lt (fun h => Nat.not_lt_of_ge hpow ((Nat.pow_lt_pow_iff_left hA.ne').mpr h))

private theorem scaled_total {A n σ M K : Nat} (hn : 0 < n) (hσ : 0 < σ)
    (hu : n < (σ+1) ^ (A+1)) (hbound : σ * M ≤ K * n ^ 2) :
    M ^ (A+1) ≤ (2*K) ^ (A+1) * n ^ (2*A+1) := by
  have hh : (σ+1) * M ≤ 2 * K * n ^ 2 := by
    calc
      _ ≤ 2 * σ * M := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * (σ * M) := by ring
      _ ≤ 2 * (K * n ^ 2) := Nat.mul_le_mul_left _ hbound
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_left _ hn
  calc
    _ ≤ (σ+1) ^ (A+1) * M ^ (A+1) := Nat.mul_le_mul_right _ hu.le
    _ = ((σ+1) * M) ^ (A+1) := (Nat.mul_pow ..).symm
    _ ≤ (2 * K * n ^ 2) ^ (A+1) := Nat.pow_le_pow_left hh _
    _ = _ := by
      rw [Nat.mul_pow (2*K),← Nat.pow_mul,show 2*(A+1) = (2*A+1)+1 by omega,
        Nat.pow_succ n (2*A+1)]
      ring

/-- Powered form of an O_f(n^(1+A/(A+1))) bound, A = 2^f. -/
def AdditiveSize (f n M : Nat) : Prop :=
  M ^ (2 ^ f + 1) ≤
    (2 * (4 * Counting.factor f + (f+2))) ^ (2 ^ f + 1) * n ^ (2 * 2 ^ f + 1)

end Cluster

open Cluster

universe u

/-- Theorem 33 (also Theorem 7). The returned subgraph is resilient to
f+1 failures and counts actual undirected edges. -/
theorem theorem33 {V : Type u} [Fintype V] [DecidableEq V] (G : Graph V) (f : Nat) :
    ∃ H, Spanner G H (f+1) 4 ∧ AdditiveSize f (Fintype.card V) (edges H).card := by
  by_cases hn : 0 < Fintype.card V
  · obtain ⟨σ,hpos,hσ,hl,hu⟩ := root_scale (A := 2^f) hn
    obtain ⟨C,hC,hred⟩ := reduction G hσ (f+1)
    obtain ⟨J,hJ,hsize⟩ := theorem31 G C f
    obtain ⟨H,hsp,hbound⟩ := hred _ hJ
    refine ⟨H,hsp,?_⟩
    unfold Counting.Size at hsize
    rw [hC] at hsize
    have hJ' := scaled_subset (Nat.pow_pos (by decide)) hsize hl
    apply scaled_total hn hpos hu
    rw [Nat.add_mul]
    exact hbound.trans (Nat.add_le_add_right hJ' _)
  · have hempty : edges G = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro e _
      induction e using Sym2.ind with
      | _ x _ => exact hn (Fintype.card_pos_iff.mpr ⟨x⟩)
    refine ⟨G,⟨fun h => h,fun _ _ _ _ _ p hw => ⟨p,hw,by omega⟩⟩,?_⟩
    unfold AdditiveSize
    rw [hempty,Finset.card_empty,Nat.zero_pow (Nat.succ_pos _)]
    exact Nat.zero_le _

end RestorableShortestPaths
