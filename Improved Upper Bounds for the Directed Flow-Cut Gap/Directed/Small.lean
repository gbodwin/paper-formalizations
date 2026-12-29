import Directed.Param
namespace Directed.Program
open Finset
variable {K V : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [LinearOrder V] [Fintype V] {L : K}

/-- Keep fewer than L labels when the size bound permits a trivial cut. -/
def smallCut (V : Type) [LinearOrder V] [Fintype V] (L : K) (coin : Tape) :=
  let xs := (univ.sort (· ≤ ·) : List V)
  let k := ((List.range (Fintype.card V)).filter (fun i : ℕ => (i:K)+1 < L)).length
  let ys := if 0 < Fintype.card V ∧ coin 0 0 0 then xs.reverse else xs
  univ \ (ys.take k).toFinset

theorem smallCut_spec (G : V → V → Prop) (hl : 1 ≤ L) (coin : Tape) :
    Transversal G L (smallCut V L coin) := by
  intro a b hab l hp
  let k := ((List.range (Fintype.card V)).filter (fun i : ℕ => (i:K)+1 < L)).length
  have hk : (k:K) < L := by
    suffices ∀ n : ℕ, (↑((List.range n).filter (fun i : ℕ => (i:K)+1 < L)).length:K) < L from this _
    intro n
    induction n with
    | zero => simpa using zero_lt_one.trans_le hl
    | succ n ih =>
      rw [List.range_succ,List.filter_append,List.length_append]
      by_cases e : (n:K)+1 < L
      · simp [e]
        refine lt_of_le_of_lt ?_ e
        have hle := List.length_filter_le (fun i : ℕ => decide ((i:K)+1 < L)) (List.range n)
        rw [List.length_range] at hle
        exact add_le_add (Nat.cast_le.mpr hle) le_rfl
      · simpa [e] using ih
  let xs := (univ.sort (· ≤ ·) : List V)
  let ys := if 0 < Fintype.card V ∧ coin 0 0 0 then xs.reverse else xs
  by_contra! e
  have hs : l.toFinset ⊆ (ys.take k).toFinset := by
    intro x hx
    exact of_not_not fun h => e _ (List.mem_toFinset.mp hx) (mem_sdiff.mpr ⟨mem_univ _,h⟩)
  have hn : l.length ≤ k := by
    rw [← List.toFinset_card_of_nodup hp.2.1]
    exact (card_le_card hs).trans ((List.toFinset_card_le _).trans (by simp))
  exact hk.not_ge ((hab l hp).trans (Nat.cast_le.mpr hn))
end Directed.Program
