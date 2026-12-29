import GreedyShortcuts.ComputedSCC
import GreedyShortcuts.RawGraphGreedyBounds
import GreedyShortcuts.SCCGeneral

/-! Executable SCC reduction for the original unweighted Algorithm 1.
The same computed condensation and its actual greedy output are used in the
vertex-level legality, size, and hop theorems. -/
namespace GreedyShortcuts.RawSCCGreedy

open DirectedPaths ComputedSCC

variable {n : ℕ}

def output (edge : Fin n → Fin n → Bool) (β : ℕ) : Finset (Fin n × Fin n) :=
  let D := build edge
  D.model.lifted (RawGraphGreedy.output D.adjacency β)

theorem output_legal (edge : Fin n → Fin n → Bool) (β : ℕ) (hβ : 1 ≤ β) :
    output edge β ⊆ candidates (RawGraphGreedy.Graph edge) := by
  let D := build edge
  have hJ := RawGraphGreedy.output_legal D.adjacency β hβ
  change _ ⊆ candidates (fun a b => D.adjacency a b = true) at hJ
  rw [D.graph_eq] at hJ
  exact D.model.lifted_legal hJ

theorem output_reachable_iff (edge : Fin n → Fin n → Bool) (β : ℕ) (hβ : 1 ≤ β) (s t : Fin n) :
    Reachable (augment (RawGraphGreedy.Graph edge) (output edge β)) s t ↔
      Reachable (RawGraphGreedy.Graph edge) s t :=
  reachable_augment_iff _ _ (output_legal edge β hβ) s t

theorem output_hop_bound (edge : Fin n → Fin n → Bool) (β : ℕ) (hβ : 1 ≤ β) {s t : Fin n}
    (hs : Reachable (RawGraphGreedy.Graph edge) s t) :
    hopDist (augment (RawGraphGreedy.Graph edge) (output edge β)) s t ≤ 3*β+2 := by
  let D := build edge
  apply D.model.lifted_hop_bound _ β _ hs
  have hJ : ∀ a b, Reachable (fun a b => D.adjacency a b = true) a b →
      hopDist (augment (fun a b => D.adjacency a b = true) (RawGraphGreedy.output D.adjacency β)) a b ≤ β :=
    fun _ _ => RawGraphGreedy.output_hop_bound D.adjacency β hβ
  rwa [D.graph_eq] at hJ

theorem output_card_le (edge : Fin n → Fin n → Bool) (β : ℕ) :
    (output edge β).card ≤ 2*n+(RawGraphGreedy.output (build edge).adjacency β).card := by
  simpa only [output, Fintype.card_fin] using
    (build edge).model.lifted_card (RawGraphGreedy.output (build edge).adjacency β)

theorem output_card_log_bound (edge : Fin n → Fin n → Bool) (β : ℕ) (hβ : 1 ≤ β)
    (hq : 2 ≤ (build edge).count) :
    let q := (build edge).count
    ((output edge β).card : ℝ) ≤ 2*(n:ℝ) + 4*Real.logb 2 (q:ℝ) *
      (16385*(q:ℝ)^(3/(2:ℝ))/(β:ℝ)^(3/(2:ℝ)) + 147456*(q:ℝ)^2/(β:ℝ)^3) := by
  let D := build edge
  have h : ((output edge β).card:ℝ) ≤ 2*(n:ℝ) + ((RawGraphGreedy.output D.adjacency β).card:ℝ) := by
    exact_mod_cast output_card_le edge β
  exact h.trans (add_le_add (le_refl _) (RawGraphGreedy.output_card_dag D.adjacency D.acyclic β hβ hq))

theorem output_card_of_one_component (edge : Fin n → Fin n → Bool) (β : ℕ) (hβ : 1 ≤ β)
    (hq : (build edge).count ≤ 1) : (output edge β).card ≤ 2*n := by
  have he := RawGraphGreedy.output_empty_of_le_target (build edge).adjacency β hβ (hq.trans hβ)
  simpa only [he, Finset.card_empty, Nat.add_zero] using output_card_le edge β

theorem output_card_kernel (edge : Fin n → Fin n → Bool) (β : ℕ) (hβ : 8 ≤ β) (hn : n ≤ β^3) :
    (output edge β).card ≤ (Nat.log 2 (n^3)+1)*(131074*n+1) := by
  let D := build edge
  exact KernelBalance.scc_card_of_blocks n D.count β _ _ hβ D.count_le hn
    (RawGraphGreedy.output_card_dag_blocks D.adjacency D.acyclic β 8 hβ (le_refl _))
    (output_card_le edge β)

theorem output_card_any (edge : Fin n → Fin n → Bool) (β : ℕ) (hβ : 1 ≤ β) :
    (output edge β).card ≤ (Nat.log 2 (n^3)+1)*132000*(n+n^2/β^3+1) := by
  let D := build edge
  have hquad : (output edge β).card ≤ n^2 := by
    simpa only [Fintype.card_fin] using
      (Finset.card_le_card (output_legal edge β hβ)).trans (GraphGreedy.candidates_card_le (RawGraphGreedy.Graph edge))
  exact SCCGeneral.card_any_of_blocks n D.count β _ _ hβ D.count_le
    (fun h => RawGraphGreedy.output_card_dag_blocks D.adjacency D.acyclic β 8 h (le_refl _))
    (output_card_le edge β) hquad

theorem target_hop_bound (edge : Fin n → Fin n → Bool) (B : ℕ) (hB : 5 ≤ B) {s t : Fin n}
    (hs : Reachable (RawGraphGreedy.Graph edge) s t) :
    hopDist (augment (RawGraphGreedy.Graph edge) (output edge ((B-2)/3))) s t ≤ B :=
  (output_hop_bound edge _ (by omega) hs).trans (by omega)

end GreedyShortcuts.RawSCCGreedy
