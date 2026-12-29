import GreedyShortcuts.ChainReferenceGreedy
import GreedyShortcuts.PathFourPackedOutput
import GreedyShortcuts.SCCStars

/-! The concrete DAG output couples the modified greedy rule with the
already constructed uniform cover and four-hop preprocessing. -/
namespace GreedyShortcuts.UniformChainPacking

open Finset SimpleGraph DirectedPaths ChainCover ChainFixedReference
open LinearDistancePreservers.ConsistentTiebreaking
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable abbrev referencePackedContext (G : V → V → Prop)
    (hG : CanonicalSegments.Acyclic G) (r : ℕ) :=
  context G hG r (6*PathFour.height r+1) (PathFour.ambientWitness r r (Nat.le_refl _))

noncomputable def referencePackedOutput (G : V → V → Prop)
    (hG : CanonicalSegments.Acyclic G) (r : ℕ) (hr : 4 ≤ r) : Finset (V × V) :=
  let T := referencePackedContext G hG r
  shortcuts T (priorities T) r hr

/-- Any stopped fixed-reference trace with the concrete cover has the DAG
size and hop bounds. Priorities are fixed throughout the trace. -/
theorem referencePackedTrace_spec (G : V → V → Prop) (hG : CanonicalSegments.Acyclic G)
    (r : ℕ) (hr : 4 ≤ r) (hn : Fintype.card V ≤ r^3)
    (P : Priorities (referencePackedContext G hG r))
    (R : ArgminTrace (referencePackedContext G hG r) P r)
    (i : ℕ) (hstop : stopped (referencePackedContext G hG r) P r (R.edges i)) :
    let J := (referencePackedContext G hG r).base ∪ R.edges i
    J ⊆ candidates G ∧
    J.card ≤ (6*PathFour.height r+1)*Fintype.card V+256*Fintype.card V+2 ∧
    ∀ s t, Reachable G s t → ∃ q : DWalk s t,
      Allowed (augment G J) q ∧ q.length ≤ 7*r+2 := by
  classical
  let W := PathFour.ambientWitness r r (Nat.le_refl _)
  let T := referencePackedContext G hG r
  have hcover := context_cover G hG r (6*PathFour.height r+1) (by omega) W
  have h := ArgminTrace.output_bounds T P hr hcover R i hstop
  have hI : Fintype.card {c // c∈packing G r} ≤ r^2 := by
    have hpack := packing_card_mul G r
    have hm : (packing G r).card*r ≤ r^2*r := by nlinarith
    have hc := Nat.le_of_mul_le_mul_right hm (by omega : 0 < r)
    simpa only [Fintype.card_coe] using hc
  have hbudget : budget T r ≤ 256*Fintype.card V+2 :=
    budget_le_of_chain_count T r (by omega) hI
  refine ⟨h.1,?_,?_⟩
  · have hc := h.2.1
    change (T.base ∪ R.edges i).card ≤ (6*PathFour.height r+1)*Fintype.card V+budget T r at hc
    exact hc.trans (by omega)
  · intro s t hst
    obtain ⟨q,hq,hlen⟩ := h.2.2 s t hst
    exact ⟨q,hq,by omega⟩

theorem referencePackedOutput_spec (G : V → V → Prop) (hG : CanonicalSegments.Acyclic G)
    (r : ℕ) (hr : 4 ≤ r) (hn : Fintype.card V ≤ r^3) :
    referencePackedOutput G hG r hr ⊆ candidates G ∧
    (referencePackedOutput G hG r hr).card ≤ (6*PathFour.height r+1)*Fintype.card V +
      256*Fintype.card V+2 ∧
    ∀ s t, Reachable G s t → ∃ q : DWalk s t,
      Allowed (augment G (referencePackedOutput G hG r hr)) q ∧ q.length ≤ 7*r+2 := by
  let T := referencePackedContext G hG r
  let P := priorities T
  let A := algorithm T P r hr
  exact referencePackedTrace_spec G hG r hr hn P (canonicalTrace T P hr) A.candidates.card
    A.run_terminates

noncomputable def referenceRadius (n : ℕ) : ℕ := max 4 (radius n)

theorem referenceRadius_spec (n : ℕ) :
    4 ≤ referenceRadius n ∧ n ≤ (referenceRadius n)^3 :=
  ⟨le_max_left _ _,(radius_spec n).2.trans (Nat.pow_le_pow_left (le_max_right _ _) 3)⟩

/-- The cutoff is exactly the least integer at least four whose cube covers
the input size. -/
theorem referenceRadius_le_iff (n r : ℕ) :
    referenceRadius n ≤ r ↔ 4 ≤ r ∧ n ≤ r^3 := by
  constructor
  · intro h
    have hs := referenceRadius_spec n
    exact ⟨hs.1.trans h, hs.2.trans (Nat.pow_le_pow_left h 3)⟩
  · rintro ⟨hr, hn⟩
    exact max_le hr (radius_min n r (by omega) hn)

theorem referenceRadius_power_le (n : ℕ) (hn : 0 < n) :
    (referenceRadius n)^3 ≤ 64*n := by
  by_cases hsmall : radius n ≤ 4
  · rw [referenceRadius,max_eq_left hsmall]
    omega
  · rw [referenceRadius,max_eq_right (by omega : 4 ≤ radius n)]
    have hprev := radius_predecessor n (by omega)
    have hle : radius n ≤ 2*(radius n-1) := by omega
    have hp := Nat.pow_le_pow_left hle 3
    rw [mul_pow] at hp
    norm_num at hp
    omega

noncomputable def referenceDefaultOutput (G : V → V → Prop)
    (hG : CanonicalSegments.Acyclic G) : Finset (V × V) :=
  referencePackedOutput G hG (referenceRadius (Fintype.card V)) (referenceRadius_spec _).1

/-- Fully supplied integer-scale DAG theorem. The graph may have no vertices.
For positive n, referenceRadius_power_le bounds the cube-root hop scale. -/
theorem referenceDefaultOutput_spec (G : V → V → Prop) (hG : CanonicalSegments.Acyclic G) :
    let r := referenceRadius (Fintype.card V)
    referenceDefaultOutput G hG ⊆ candidates G ∧
    (referenceDefaultOutput G hG).card ≤ (6*PathFour.height r+1)*Fintype.card V +
      256*Fintype.card V+2 ∧
    ∀ s t, Reachable G s t → ∃ q : DWalk s t,
      Allowed (augment G (referenceDefaultOutput G hG)) q ∧ q.length ≤ 7*r+2 :=
  referencePackedOutput_spec G hG _ (referenceRadius_spec _).1 (referenceRadius_spec _).2

end GreedyShortcuts.UniformChainPacking

namespace GreedyShortcuts.ChainFixedReference

open DirectedPaths SCCQuotient UniformChainPacking
open LinearDistancePreservers.ConsistentTiebreaking
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The verified SCC reduction lifts the modified algorithm's actual output. -/
noncomputable def directedOutput (G : V → V → Prop) : Finset (V × V) :=
  lifted G (referenceDefaultOutput (graph G) (acyclic G))

private theorem lift_reference_bounds (G : V → V → Prop) (r : ℕ)
    (J : Finset (Component G × Component G))
    (hJ : J ⊆ candidates (graph G) ∧
      J.card ≤ (6*PathFour.height r+1)*Fintype.card (Component G)+256*Fintype.card (Component G)+2 ∧
      ∀ a b, Reachable (graph G) a b → ∃ q : DWalk a b,
        Allowed (augment (graph G) J) q ∧ q.length ≤ 7*r+2) :
    lifted G J ⊆ candidates G ∧
    (lifted G J).card ≤ 2*Fintype.card V+(6*PathFour.height r+1)*Fintype.card (Component G)+
      256*Fintype.card (Component G)+2 ∧
    ∀ s t, Reachable G s t → hopDist (augment G (lifted G J)) s t ≤ 21*r+8 := by
  refine ⟨lifted_legal G hJ.1,?_,?_⟩
  · have hc := lifted_card G J
    have hj := hJ.2.1
    omega
  · intro s t hst
    have hq : ∀ a b, Reachable (graph G) a b →
        hopDist (augment (graph G) J) a b ≤ 7*r+2 := by
      intro a b hab
      obtain ⟨p,hp,hlen⟩ := hJ.2.2 a b hab
      exact (hopDist_le_walk _ p hp).trans hlen
    have hh := lifted_hop_bound G J (7*r+2) hq hst
    omega

theorem directedOutput_spec (G : V → V → Prop) :
    let q := Fintype.card (Component G)
    let r := referenceRadius q
    directedOutput G ⊆ candidates G ∧
    (directedOutput G).card ≤ 2*Fintype.card V+(6*PathFour.height r+1)*q+256*q+2 ∧
    ∀ s t, Reachable G s t → hopDist (augment G (directedOutput G)) s t ≤ 21*r+8 :=
  lift_reference_bounds G _ _ (referenceDefaultOutput_spec (graph G) (acyclic G))

/-- The raw directed-input bounds apply to every argmin trace on the
condensation. The state at the budget is already stopped and remains final. -/
theorem directedTraceOutput_spec (G : V → V → Prop)
    (P : Priorities
      (referencePackedContext (graph G) (acyclic G) (referenceRadius (Fintype.card (Component G)))))
    (R : ArgminTrace
      (referencePackedContext (graph G) (acyclic G) (referenceRadius (Fintype.card (Component G))))
      P (referenceRadius (Fintype.card (Component G)))) :
    let q := Fintype.card (Component G)
    let r := referenceRadius q
    let T := referencePackedContext (graph G) (acyclic G) r
    let H := lifted G (T.base ∪ R.edges (budget T r))
    H ⊆ candidates G ∧ H.card ≤ 2*Fintype.card V+(6*PathFour.height r+1)*q+256*q+2 ∧
    ∀ s t, Reachable G s t → hopDist (augment G H) s t ≤ 21*r+8 := by
  let q := Fintype.card (Component G)
  let r := referenceRadius q
  let T := referencePackedContext (graph G) (acyclic G) r
  have hs := referenceRadius_spec q
  exact lift_reference_bounds G r _ (referencePackedTrace_spec (graph G) (acyclic G) r hs.1 hs.2 P R _
    (ArgminTrace.stopped_after_budget T P hs.1 R))

/-- The output preserves exactly the original reachability relation. -/
theorem directedOutput_reachable_iff (G : V → V → Prop) (s t : V) :
    Reachable (augment G (directedOutput G)) s t ↔ Reachable G s t :=
  reachable_augment_iff G _ (directedOutput_spec G).1 s t

/-- A size bound stated directly in terms of the number of original vertices. -/
theorem component_size_bound {n q : ℕ} (hqn : q ≤ n) (hn : 4 ≤ n) :
    2*n+(6*PathFour.height (referenceRadius q)+1)*q+256*q+2 ≤ (6*PathFour.height n+259)*n+2 := by
  let r := referenceRadius q
  have hrn : r ≤ n :=
    (referenceRadius_le_iff q n).2 ⟨hn, hqn.trans (le_self_pow (by omega) (by decide))⟩
  have hheight : PathFour.height r ≤ PathFour.height n :=
    PathFour.height_min (hrn.trans (PathFour.height_spec n))
  have hm : (6*PathFour.height r+1)*q ≤ (6*PathFour.height n+1)*n :=
    Nat.mul_le_mul (by omega) hqn
  change 2*n+(6*PathFour.height r+1)*q+256*q+2 ≤ (6*PathFour.height n+259)*n+2
  nlinarith

theorem directedOutput_card_le (G : V → V → Prop) (hn : 4 ≤ Fintype.card V) :
    (directedOutput G).card ≤ (6*PathFour.height (Fintype.card V)+259)*Fintype.card V+2 :=
  (directedOutput_spec G).2.1.trans (component_size_bound (component_card G) hn)

/-- Express the condensation-scale hop bound in terms of original vertices. -/
theorem component_hop_cube_bound {n q h : ℕ} (hq : 0 < q) (hqn : q ≤ n)
    (hh : h ≤ 21*referenceRadius q+8) : h^3 ≤ 778688*n := by
  let r := referenceRadius q
  have hrc : r^3 ≤ 64*n :=
    (referenceRadius_power_le q hq).trans (Nat.mul_le_mul_left _ hqn)
  have hr : 4 ≤ r := (referenceRadius_spec q).1
  have hb : h ≤ 23*r := hh.trans (by change 21*r+8 ≤ 23*r; omega)
  have hp := Nat.pow_le_pow_left hb 3
  rw [mul_pow] at hp
  exact hp.trans (by nlinarith)

/-- The cube of the actual augmented hop distance is linear in the original
number of vertices. This expresses the hop exponent using integer arithmetic. -/
theorem directedOutput_hop_cube_le (G : V → V → Prop) {s t : V}
    (hst : Reachable G s t) :
    (hopDist (augment G (directedOutput G)) s t)^3 ≤ 778688*Fintype.card V := by
  let : Nonempty (Component G) := ⟨component G s⟩
  exact component_hop_cube_bound Fintype.card_pos (component_card G) ((directedOutput_spec G).2.2 s t hst)

end GreedyShortcuts.ChainFixedReference
