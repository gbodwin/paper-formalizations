import Spanning.OutTape
import Spanning.FixedSupport

namespace Spanning.Out
open Finset Shuffle Levels Random Adjacency
variable {n d : ℕ} {I : Input n}

theorem rank_source (x : SeedFor I d) {y : Runs n (extra n+1)}
    (h : (ranks I d x).val = some y) :
    ∃ z ∈ inputRanks I (extra n), y = strip d z := by
  rw [ranks,(rank_steps ..).1] at h
  refine supported_by _ (strip d) _ ?_ x h
  intro f
  rw [roll,ranks_ideal]
  rfl

theorem all_outputs (hn : 2 ≤ n) (x : SeedFor I d) :
    (obtainOracle I d x).steps ≤ allowance n d ∧
    ∀ a, (obtainOracle I d x).val = some a →
      RAM.Readable a ∧ ∃ G, Answers (readSSS n) a I G ∧ Spans I.graph G := by
  have bound : depth I d (extra n) ≤ (extra n+1)*(n*d) :=
    (depth_cap ..).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (min_le_left ..)))
  have g : (ranks I d x).steps ≤ (extra n+1)*(n*d)*effort (trials n) (Nat.clog 2 n)+1 :=
    (rank_steps x _).2.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ bound) _)
  cases e : (ranks I d x).val with
  | none =>
    simp only [obtainOracle,e]
    refine ⟨?_,fun _ h => by contradiction⟩
    unfold allowance
    linarith
  | some y =>
    obtain ⟨z,m,rfl⟩ := rank_source x e
    have t : z ∈ Spanning.tapes (allTapes I) (extra n+1) := m
    obtain ⟨ok,cost⟩ := build_ok _ (listed_size t d)
    have eq : listed I d (strip d z) = listed I d z := listed_short I d z
    simp only [obtainOracle,e,eq,access_count m]
    refine ⟨?_,?_⟩
    · unfold allowance
      linarith
    · intro a h
      cases h
      exact ⟨output_safe hn _ ok,_,oracle_ok ok I,(sweep_graph _ (listed_sub t d)).1⟩

end Spanning.Out
