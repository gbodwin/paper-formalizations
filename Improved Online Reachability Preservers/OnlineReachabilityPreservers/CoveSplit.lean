import OnlineReachabilityPreservers.ReturnStartsSplit
import OnlineReachabilityPreservers.RowBandCrossing

/-! A short route need only be blocked when both ends are retained.
Repeated intersections of the original rows are allowed. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Cove
open Finset Detour HalfCrossing Comparison RowBand
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn
variable {n p W M k r : ℕ} {rows : Family n p} {T : Fin p → Finset (Fin n)}

def Return (rows : Family n p) (W k : ℕ) (i : Fin p) (x y : Fin n) (a : List (Fin p)) : Prop :=
  Before rows i x y ∧ block rows W i x < block rows W i y ∧
    Route rows y x a ∧ a.Nodup ∧ i ∉ a ∧ a.length ≤ k-4

def Apart (rows : Family n p) (W k : ℕ) (T : Fin p → Finset (Fin n)) : Prop :=
  ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, ∀ a, ¬ Return rows W k i x y a

theorem Apart.split (ok : Apart rows W k T) (ss : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) k) (lo : 6 ≤ k) :
    HalfBridgeFree (Before (marked rows W T)) k := by
  let J := ListBlockIndex rows W
  let parent (j : J) := j.fst
  let pieces := marked rows W T
  have sub (j) : (pieces j).Sublist (splitListPaths rows W j) := List.filter_sublist
  have mono : Monotone parent := block_parent_mono (fun i => (rows i).toFinset) W
  refine Splice.project parent mono ss (fun j => (sub j).trans List.filter_sublist)
    (fun {i j} ne same {_} l r =>
      splitListPaths_disjoint ne same ((sub i).subset l) ((sub j).subset r)) ?_ free lo ?_
  · intro i j ne same
    rcases contiguousBlocks_separated ne same with sep|sep
    · exact Or.inl fun {_ _} l r => sep ((sub i).subset l) ((sub j).subset r)
    exact Or.inr fun {_ _} l r => sep ((sub i).subset l) ((sub j).subset r)
  intro i j x y a same left right rev path clean other len
  rcases i with ⟨i,u⟩
  rcases j with ⟨j,v⟩
  change i = j at same
  subst j
  obtain ⟨_,ey,hy⟩ := mem_marked.mp left
  obtain ⟨_,ex,hx⟩ := mem_marked.mp right
  have weak : block rows W i x ≤ block rows W i y := Nat.div_le_div_right rev.2.2.le
  rcases weak.eq_or_lt with eq|lt
  · exact congrArg (fun z => (⟨i,z⟩ : J)) (Fin.ext (ey.symm.trans (eq.symm.trans ex)))
  exact (ok i x hx y hy a ⟨rev,lt,path,clean,other,len⟩).elim

end OnlineReachabilityPreservers.Cove
