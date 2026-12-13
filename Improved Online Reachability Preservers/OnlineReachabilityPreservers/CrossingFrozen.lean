import OnlineReachabilityPreservers.CrossingScale
import OnlineReachabilityPreservers.FrozenDistinctCleaning

/-! Cleaning with all four caps relative to the starting averages.
At the same cutoff only the positions whose first return is long
require a separate bound. Raising the input cutoff removes that test. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Crossing
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p k h r : ℕ} {src : Fin p → List (Fin n)}

/-- The target cutoff is h+5. The last inequality allows at most one
twentieth of the original mass to have first return length in (r,h].
The block width in both counts is computed before any erasure. -/
theorem frozen (ss : ∀ i, (src i).Nodup) (free : BridgeFree (Before src) k)
    (hn : 0 < n) (hp : 0 < p) (large : 2 ≤ h) (target : h+5 ≤ k)
    (pos : 0 < r) (budget : 2*r+7 ≤ k)
    (dense : scale r * max n p ≤ ∑ i, (src i).length)
    (room : (scale r)^7 * min n p ≤ 512*(∑ i, (src i).length) ∨
      (scale r)^42 * (n*p)^3 ≤ (512 * max n p)^7)
    (few : let M := ∑ i, (src i).length
           20*cost src (4*M/p) h ≤ M + 20*cost src (4*M/p) r) :
    let M := ∑ i, (src i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ out : Fin q → List (Fin v),
      Function.Injective out ∧ (∀ j, out j ≠ [] ∧ (out j).Nodup) ∧
      BridgeFree (Before out) (h+5) ∧
      M ≤ 16*(∑ j, (out j).length) ∧ (∑ j, (out j).length) ≤ M ∧ frozenListCaps n p M out := by
  intro M
  have high : 8*max n p ≤ M :=
    (Nat.mul_le_mul_right _ (show 8 ≤ scale r by rw [scale_eq];omega)).trans dense
  have dn : 8*n ≤ M := by omega
  have dp : 8*p ≤ M := by omega
  by_cases many : M ≤ 20*cost src (4*M/p) r
  · have size := heavy ss free hn hp budget pos (by change p ≤ M;omega) dense many
    have lattice := overlap (show 0 < M by omega) room size
    obtain ⟨v,hv,q,hq,out,d,s,f,keep,cap,caps⟩ :=
      exists_frozen_full_all_of_symmetric_density hn hp dn dp lattice
    exact ⟨v,hv,q,hq,out,d,s,fun j _ => f j,by omega,cap,caps⟩
  have ok : BridgeFree (Before src) (h+5) := fun _ le => free (le.trans target)
  change 20*cost src (4*M/p) h ≤ M + 20*cost src (4*M/p) r at few
  have small : 10*cost src (4*M/p) h ≤ M := by omega
  obtain ⟨v,hv,q,hq,out,nd,f,keep,cap,caps⟩ :=
    clean ss ok large hn hp dn (by change p ≤ M;omega) small
  obtain ⟨inj,ne⟩ := frozen_length_distinct_of_large_mean nd f.halfFree (by omega) hp (by omega) caps
  exact ⟨v,hv,q,hq,out,inj,fun j => ⟨ne _,nd _⟩,f,keep,cap,caps⟩

/-- A linear input cutoff suffices at large starting averages.
For an output cutoff s = h+5 we assume exclusion through 2s−3.
No hypothesis on returns, cycles, or intersections is needed. -/
theorem frozen_linear_cutoff (src : Fin p → List (Fin n))
    (ss : ∀ i, (src i).Nodup) (free : BridgeFree (Before src) (2*h+7))
    (hn : 0 < n) (hp : 0 < p) (large : 2 ≤ h)
    (dense : 491520*h*max n p ≤ ∑ i, (src i).length)
    (room : (491520*h)^42 ≤ max n p) :
    let M := ∑ i, (src i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ out : Fin q → List (Fin v),
      Function.Injective out ∧ (∀ j, out j ≠ [] ∧ (out j).Nodup) ∧
      BridgeFree (Before out) (h+5) ∧
      M ≤ 16*(∑ j, (out j).length) ∧ (∑ j, (out j).length) ≤ M ∧ frozenListCaps n p M out := by
  exact frozen ss free hn hp large (by omega) (r := h) (by omega) le_rfl
    (by rw [scale_eq];exact dense) (.inr (ample (by rw [scale_eq];exact room)))
    (Nat.le_add_left _ _)

/-- With unchanged input and output cutoff h+5, take r up to
⌊(h−2)/2⌋. The first-return tail condition still matters. -/
theorem frozen_same_cutoff (src : Fin p → List (Fin n))
    (ss : ∀ i, (src i).Nodup) (free : BridgeFree (Before src) (h+5))
    (hn : 0 < n) (hp : 0 < p) (pos : 0 < r) (budget : 2*r+2 ≤ h)
    (dense : 491520*r*max n p ≤ ∑ i, (src i).length)
    (room : (491520*r)^42 ≤ max n p)
    (few : let M := ∑ i, (src i).length
           20*cost src (4*M/p) h ≤ M + 20*cost src (4*M/p) r) :
    let M := ∑ i, (src i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ out : Fin q → List (Fin v),
      Function.Injective out ∧ (∀ j, out j ≠ [] ∧ (out j).Nodup) ∧
      BridgeFree (Before out) (h+5) ∧
      M ≤ 16*(∑ j, (out j).length) ∧ (∑ j, (out j).length) ≤ M ∧ frozenListCaps n p M out := by
  exact frozen ss free hn hp (by omega) le_rfl pos (by omega)
    (by rw [scale_eq];exact dense) (.inr (ample (by rw [scale_eq];exact room))) few

end OnlineReachabilityPreservers.Crossing
