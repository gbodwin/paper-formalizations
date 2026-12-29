import GreedyShortcuts.FiniteExecutableHitting
import GreedyShortcuts.FiniteReachabilityDP
import GreedyShortcuts.KernelDetours
import Mathlib.Data.Finset.Sort

/-! Construct the small directed kernel from raw adjacency. A greedy hitting
set covers the sets of vertices on at least one shortest path for each
exact-radius pair. Only hop distances are needed to build these sets. -/
namespace GreedyShortcuts.RawKernelSamples

open Finset DirectedPaths FiniteReachabilityDP
open LinearDistancePreservers.ConsistentTiebreaking

variable {n : ℕ}

def pairs (dist : Vector (Vector ℕ n) n) (r : ℕ) : Finset (Fin n × Fin n) :=
  univ.filter fun e => dist[e.2][e.1] < n+1 ∧ dist[e.2][e.1] = r

def points (dist : Vector (Vector ℕ n) n) (r : ℕ) (e : Fin n × Fin n) : Finset (Fin n) :=
  univ.filter fun v => dist[v][e.1] < n+1 ∧ dist[e.2][v] < n+1 ∧
    dist[v][e.1] + dist[e.2][v] = r

def samples (dist : Vector (Vector ℕ n) n) (r : ℕ) : Finset (Fin n) :=
  FiniteExecutableHitting.output (pairs dist r) (points dist r)

private theorem mem_pairs (edge : Fin n → Fin n → Bool) (r : ℕ) (s t : Fin n) :
    (s,t) ∈ pairs (hopTable edge) r ↔
      Reachable (fun u v => edge u v = true) s t ∧ hopDist (fun u v => edge u v = true) s t = r := by
  let G := fun u v => edge u v = true
  simp only [pairs, mem_filter, mem_univ, true_and]
  change ((hopTable edge)[t][s] < n+1 ∧ (hopTable edge)[t][s] = r) ↔ _
  rw [hopTable_reachable edge s t]
  exact and_congr_right fun (h : Reachable G s t) => by rw [hopTable_hopDist edge h]

private theorem mem_points (edge : Fin n → Fin n → Bool) (r : ℕ) (s t v : Fin n) :
    v ∈ points (hopTable edge) r (s,t) ↔ KernelDetours.Via (fun u v => edge u v = true) r s t v := by
  simp only [points, mem_filter, mem_univ, true_and]
  change ((hopTable edge)[v][s] < n+1 ∧ (hopTable edge)[t][v] < n+1 ∧
    (hopTable edge)[v][s] + (hopTable edge)[t][v] = r) ↔ _
  rw [hopTable_reachable edge s v, hopTable_reachable edge v t]
  unfold KernelDetours.Via
  exact and_congr_right fun hsv => and_congr_right fun hvt => by
    rw [hopTable_hopDist edge hsv, hopTable_hopDist edge hvt]

theorem samples_spec (edge : Fin n → Fin n → Bool) (r : ℕ) :
    let G := fun u v => edge u v = true
    let S := samples (hopTable edge) r
    (∀ s t, Reachable G s t → hopDist G s t = r → ∃ v ∈ S, KernelDetours.Via G r s t v) ∧
    S.card ≤ (Nat.log 2 (n^2)+1)*(n/(r+1)+1) := by
  let G := fun u v => edge u v = true
  let Q := pairs (hopTable edge) r
  let F := points (hopTable edge) r
  have hF : ∀ e ∈ Q, r+1 ≤ (F e).card := by
    rintro ⟨s,t⟩ he
    obtain ⟨hr,hd⟩ := (mem_pairs edge r s t).mp he
    let p := canonical G s t hr
    have hp := canonical_optimal G s t hr
    have hpLen : p.length = r := (hopDist_eq G hr).symm.trans hd
    have hh : p.support.toFinset ⊆ F (s,t) := by
      intro v hv
      have hv' := KernelDetours.via_of_support hp (List.mem_toFinset.mp hv)
      exact (mem_points edge r s t v).mpr (hpLen ▸ hv')
    have hc := Finset.card_le_card hh
    rw [List.toFinset_card_of_nodup hp.2.1.support_nodup, SimpleGraph.Walk.length_support, hpLen] at hc
    exact hc
  have hs := FiniteExecutableHitting.output_spec Q F (r+1) (Nat.zero_lt_succ _) hF
  refine ⟨?_,?_⟩
  · intro s t hst hdist
    obtain ⟨v,hv,hS⟩ := hs.1 (s,t) ((mem_pairs edge r s t).mpr ⟨hst,hdist⟩)
    exact ⟨v,hS,(mem_points edge r s t v).mp hv⟩
  · have hQ : Q.card ≤ n^2 := by
      simpa only [Fintype.card_prod, Fintype.card_fin, pow_two] using Finset.card_le_univ Q
    exact hs.2.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.log_mono_right hQ) 1))

structure Data (edge : Fin n → Fin n → Bool) (r : ℕ) where
  count : ℕ
  model : KernelLift.Kernel (fun u v => edge u v = true) (Fin count) (2*r) (2*r+2)
  adjacency : Fin count → Fin count → Bool
  graph_eq : (fun a b => adjacency a b = true) = model.relation
  count_le : count ≤ (Nat.log 2 (n^2)+1)*(n/(r+1)+1)

def build (edge : Fin n → Fin n → Bool) (r : ℕ) : Data edge r := by
  let T := hopTable edge
  let S := samples T r
  let f : Fin S.card ↪ Fin n := (S.orderEmbOfFin rfl).toEmbedding
  have hS := samples_spec edge r
  have hhit : KernelDetours.Hits (fun u v => edge u v = true) f r := by
    intro s t hr hd
    obtain ⟨v,hv,hvia⟩ := hS.1 s t hr hd
    have hm : v ∈ Set.range (S.orderEmbOfFin (k := S.card) rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hv
    obtain ⟨a,ha⟩ := hm
    exact ⟨a,show KernelDetours.Via _ _ _ _ (f a) from ha ▸ hvia⟩
  refine ⟨S.card, KernelDetours.kernel hhit,
    fun a b => decide (T[f b][f a] < n+1 ∧ T[f b][f a] ≤ r+1), ?_, hS.2⟩
  funext a b
  apply propext
  simp only [decide_eq_true_eq, KernelDetours.kernel, KernelDetours.relation]
  change ((hopTable edge)[f b][f a] < n+1 ∧ (hopTable edge)[f b][f a] ≤ r+1) ↔ _
  rw [hopTable_reachable edge (f a) (f b)]
  exact and_congr_right fun h => by rw [hopTable_hopDist edge h]

end GreedyShortcuts.RawKernelSamples
