import GreedyShortcuts.ComputedChainContext
import GreedyShortcuts.ChainExecutableMoment
import GreedyShortcuts.ChainLiveLateEntryBudget

/-! The complete finite DAG shortcut construction from a Boolean adjacency
input: compute the disjoint chain cover, compute its four-hop preprocessing,
and run the deterministic original-objective greedy stage. No chain, cover,
reachability, normalized-distance or preprocessing witness is supplied. -/
namespace GreedyShortcuts.RawExecutableShortcuts
open Finset SimpleGraph DirectedPaths CanonicalSegments ComputedChainPacking
open LinearDistancePreservers.ConsistentTiebreaking
variable {n : ℕ}

def data (edge : Fin n → Fin n → Bool) (hG : Acyclic (fun u v => edge u v=true)) (r : ℕ) :=
  context (fun u v => edge u v=true) hG edge (fun _ _ => Iff.rfl) r

def output (edge : Fin n → Fin n → Bool) (hG : Acyclic (fun u v => edge u v=true)) (r D : ℕ) :
    Finset (Fin n×Fin n) :=
  let T := data edge hG r
  T.base∪ChainExecutableGreedy.output T edge D

theorem output_legal (edge : Fin n → Fin n → Bool) (hG : Acyclic (fun u v => edge u v=true))
    (r D : ℕ) (hD : 2≤D) : output edge hG r D⊆candidates (fun u v => edge u v=true) := by
  apply Finset.union_subset
  · exact ChainNormalization.union_subset (data edge hG r).chains (data edge hG r).witnesses
  · exact ChainExecutableGreedy.output_legal (data edge hG r) edge (fun _ _ => Iff.rfl) D hD

theorem output_hop_bound (edge : Fin n → Fin n → Bool)
    (hG : Acyclic (fun u v => edge u v=true)) (r D : ℕ) (hr : 0<r) (hD : 2≤D)
    {s t : Fin n} (hst : Reachable (fun u v => edge u v=true) s t) :
    ∃p : DWalk s t,Allowed (augment (fun u v => edge u v=true) (output edge hG r D)) p ∧
      p.length≤2*(r-1)+5*D+4 :=
  ChainExecutableGreedy.output_hop_bound (data edge hG r) edge (fun _ _ => Iff.rfl) D hD
    (context_cover _ hG edge (fun _ _ => Iff.rfl) r hr) hst

/-- The existing weaker moment-size bound now applies to this raw-input output.
The actual chain count is bounded by n/r; no nearlinear rate is assumed. -/
theorem output_card_moment (edge : Fin n → Fin n → Bool)
    (hG : Acyclic (fun u v => edge u v=true)) (r D R : ℕ)
    (hr : 0<r) (hD : 3≤D) (hR : 0<R) (hscale : R^3≤D^2) :
    (output edge hG r D).card≤(6*PathFour.computedHeight r+1)*n+
      2*(256*(n*(n/r))/R^2+1) := by
  have hm : (lists edge r).length≤n/r := (Nat.le_div_iff_mul_le hr).mpr
    (chain_count _ hG edge (fun _ _ => Iff.rfl) r)
  have hh := ChainExecutableGreedy.shortcuts_card_moment (data edge hG r) edge
    (fun _ _ => Iff.rfl) D hD R hR hscale
  exact hh.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.add_le_add_right
    (Nat.div_le_div_right (Nat.mul_le_mul_left 256 (Nat.mul_le_mul_left n hm))) 1)) _)

private theorem lists_length_le_square (edge : Fin n → Fin n → Bool)
    (hG : Acyclic (fun u v => edge u v=true)) (r : ℕ) (hr : 0<r) (hn : n≤r^3) :
    (lists edge r).length ≤ r^2 := by
  apply Nat.le_of_mul_le_mul_right _ hr
  rw [show r^2*r = r^3 by ring]
  exact (chain_count _ hG edge (fun _ _ => Iff.rfl) r).trans hn

private theorem output_card_live_late_entry_of_count (edge : Fin n → Fin n → Bool)
    (hG : Acyclic (fun u v => edge u v=true)) (r D A M : ℕ) (hD : 2≤D)
    (hm : (lists edge r).length ≤ M*D^2)
    (hdepth : let T := data edge hG r
      ∀ st ∈ T.important, D < T.distance ∅ st.1 st.2 → T.liveLateEntryDepth ∅ st.1 st.2 ≤ A) :
    (output edge hG r D).card ≤ (6*PathFour.computedHeight r+1+32768*(A+1)^3*M)*n+2 := by
  let T := data edge hG r
  let C := 16384*(A+1)^3
  have hC : 0<C := by dsimp [C]; positivity
  have hcard : (ChainExecutableGreedy.output T edge D).card ≤ 2*(C*T.important.card/D^2+1) :=
    (ChainExecutableGreedy.represents T edge (fun _ _ => Iff.rfl) D hD).final_card_of_cubic_budget
      T.important.card D C (by omega) hC
      (T.step_cubic_bounds_of_candidate D hD C (T.live_depth_candidate_at_cutoff D hD A hdepth))
  have hS : T.important.card ≤ n*(M*D^2) := T.important_card.trans (by
    simp only [Fintype.card_fin]
    exact Nat.mul_le_mul_left n hm)
  have hbound := Nat.div_le_div_right (c := D^2) (Nat.mul_le_mul_left C hS)
  rw [show C*(n*(M*D^2)) = (C*n*M)*D^2 by ring, Nat.mul_div_cancel _ (pow_pos (by omega) _)] at hbound
  have hbase : T.base.card ≤ (6*PathFour.computedHeight r+1)*n := by
    change T.base.card ≤ T.K*n
    simpa only [ChainDistance.Context.base,Fintype.card_fin] using
      (ChainNormalization.union_card_le T.chains T.disjoint T.witnesses)
  have hout := (Finset.card_union_le T.base (ChainExecutableGreedy.output T edge D)).trans
    (Nat.add_le_add hbase hcard)
  change (output edge hG r D).card ≤ _ at hout
  exact hout.trans (by dsimp [C] at hbound ⊢; nlinarith)

/-- Conditional near-linear size for the executable original objective,
with uniform chains of length equal to the cutoff. -/
theorem output_card_live_late_entry (edge : Fin n → Fin n → Bool)
    (hG : Acyclic (fun u v => edge u v=true)) (D A : ℕ) (hD : 2≤D) (hn : n≤D^3)
    (hdepth : let T := data edge hG D
      ∀ st ∈ T.important, D < T.distance ∅ st.1 st.2 → T.liveLateEntryDepth ∅ st.1 st.2 ≤ A) :
    (output edge hG D D).card ≤ (6*PathFour.computedHeight D+1+32768*(A+1)^3)*n+2 := by
  have hm := lists_length_le_square edge hG D (by omega) hn
  simpa only [Nat.one_mul,Nat.mul_one] using
    output_card_live_late_entry_of_count edge hG D D A 1 hD (by simpa only [Nat.one_mul] using hm) hdepth

theorem output_spec_live_late_entry (edge : Fin n → Fin n → Bool)
    (hG : Acyclic (fun u v => edge u v=true)) (D A : ℕ) (hD : 2≤D) (hn : n≤D^3)
    (hdepth : let T := data edge hG D
      ∀ st ∈ T.important, D < T.distance ∅ st.1 st.2 → T.liveLateEntryDepth ∅ st.1 st.2 ≤ A) :
    let G := fun u v => edge u v=true
    let H := output edge hG D D
    H ⊆ candidates G ∧
      H.card ≤ (6*PathFour.computedHeight D+1+32768*(A+1)^3)*n+2 ∧
      (∀ s t, Reachable (augment G H) s t ↔ Reachable G s t) ∧
      ∀ s t, Reachable G s t → ∃ p : DWalk s t, Allowed (augment G H) p ∧ p.length ≤ 7*D+2 := by
  have hlegal := output_legal edge hG D D hD
  refine ⟨hlegal, output_card_live_late_entry edge hG D A hD hn hdepth,
    reachable_augment_iff _ _ hlegal, ?_⟩
  intro s t hr
  obtain ⟨p,hp,hlen⟩ := output_hop_bound edge hG D D (by omega) hD hr
  exact ⟨p,hp,by omega⟩

/-- A computed cover for the floor cube-root cutoff. This gives the
uncovered-vertex bound and the cubed form of the chain-count bound. -/
theorem floor_cutoff_cover (edge : Fin n → Fin n → Bool)
    (hG : Acyclic (fun u v => edge u v=true)) (D : ℕ) (hn : n < (D+1)^3) :
    ChainCover.IsCover (data edge hG (D+1)) D ∧ ((lists edge (D+1)).length)^3 ≤ n^2 := by
  refine ⟨by simpa [data] using context_cover _ hG edge (fun _ _ => Iff.rfl) (D+1) (by omega),?_⟩
  let m := (lists edge (D+1)).length
  have hc : m*(D+1) ≤ n := chain_count _ hG edge (fun _ _ => Iff.rfl) (D+1)
  have hm : m ≤ (D+1)^2 := lists_length_le_square edge hG (D+1) (by omega) hn.le
  calc
    m^3 = m^2*m := by ring
    _ ≤ m^2*(D+1)^2 := Nat.mul_le_mul_left _ hm
    _ = (m*(D+1))^2 := by ring
    _ ≤ n^2 := Nat.pow_le_pow_left hc 2

/-- If `D^3≤n<(D+1)^3`, the test `d'≤D` is the printed real
cube-root stopping test. The layout with length-`D+1` chains supports it. -/
theorem output_spec_live_late_entry_floor (edge : Fin n → Fin n → Bool)
    (hG : Acyclic (fun u v => edge u v=true)) (D A : ℕ) (hD : 2≤D)
    (hn₀ : D^3 ≤ n) (hn₁ : n < (D+1)^3)
    (hdepth : let T := data edge hG (D+1)
      ∀ st ∈ T.important, D < T.distance ∅ st.1 st.2 → T.liveLateEntryDepth ∅ st.1 st.2 ≤ A) :
    let G := fun u v => edge u v=true
    let H := output edge hG (D+1) D
    H ⊆ candidates G ∧
      H.card ≤ (6*PathFour.computedHeight (D+1)+1+98304*(A+1)^3)*n+2 ∧
      (∀ s t, Reachable (augment G H) s t ↔ Reachable G s t) ∧
      ∀ s t, Reachable G s t →
        ∃ p : DWalk s t, Allowed (augment G H) p ∧ p.length ≤ 7*D+4 ∧ p.length^3 ≤ 729*n := by
  have hmc := lists_length_le_square edge hG (D+1) (by omega) hn₁.le
  have hm : (lists edge (D+1)).length ≤ 3*D^2 := hmc.trans (by nlinarith)
  have hcard := output_card_live_late_entry_of_count edge hG (D+1) D A 3 hD hm hdepth
  rw [show 32768*(A+1)^3*3 = 98304*(A+1)^3 by ring] at hcard
  have hlegal := output_legal edge hG (D+1) D hD
  refine ⟨hlegal,hcard,reachable_augment_iff _ _ hlegal,?_⟩
  intro s t hr
  obtain ⟨p,hp,hlen⟩ := output_hop_bound edge hG (D+1) D (by omega) hD hr
  refine ⟨p,hp,by omega,?_⟩
  calc
    p.length^3 ≤ (9*D)^3 := Nat.pow_le_pow_left (by omega) 3
    _ = 729*D^3 := by ring
    _ ≤ 729*n := Nat.mul_le_mul_left _ hn₀

end GreedyShortcuts.RawExecutableShortcuts
