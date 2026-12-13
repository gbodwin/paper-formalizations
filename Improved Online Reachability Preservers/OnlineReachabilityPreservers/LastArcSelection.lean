import OnlineReachabilityPreservers.LastArcCut
import OnlineReachabilityPreservers.EnvelopeUpdate

/-! Either the positions without short returns already suffice, or we
can reserve an external return for every selected occurrence. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.LastArc
open Finset Detour OrderedExpansion NarrowBudget HalfCrossing AllCrossings
local notation "Before" => SourceAudit.BeforeIn
variable {n p W h L : ℕ} {src rows : Fin p → List (Fin n)} {i j c a : Fin p} {x y z t : Fin n}

open Comparison RowBand
open scoped Classical
variable {original : Family n p} {M b r : ℕ}

/-- The width and loss refer to the input before pruning. -/
structure Stage (original src rows : Family n p) : Prop where
  source : ∀ i, (src i).Sublist (original i)
  one : Unique src
  large : mass original ≤ 2*mass src
  kept : ∀ i, (rows i).Sublist (src i)
  active : mass original ≤ 512*mass rows
  ready : Ready src rows (mass original/p) 2

theorem prepare (ss : ∀ i, (original i).Nodup) (free : HalfBridgeFree (Before original) 6)
    (hp : 0 < p) (long : p ≤ mass original) :
    Flat n p 6 (mass original) 128 ∨ ∃ src rows, Stage original src rows := by
  let M := mass original
  let W := M/p
  obtain ⟨src,sub,one,ok,_,share⟩ := prune_ordered_indices ss (by decide : 3 ≤ 6) free
  have nd i := (sub i).nodup (ss i)
  have large : M ≤ 2 * mass src := by unfold M mass; exact_mod_cast share
  let U (i) := (src i).toFinset.filter fun x => ¬ Cross src W i x 2
  by_cases quiet : M ≤ 4 * ∑ i, (U i).card
  · exact .inl (flat_of_quiet nd ok one hp long
      (sum_le_sum fun i _ => (sub i).length_le) U (fun _ => filter_subset ..) quiet
      (fun _ _ m => (mem_filter.mp m).2))
  have total : mass (starts src W 2) + (∑ i, (U i).card) = mass src := by
    unfold mass
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have same : (starts src W 2 i).toFinset = (src i).toFinset.filter fun x => Cross src W i x 2 := by
      ext x
      simp [mem_starts]
    rw [← List.toFinset_card_of_nodup (show (starts src W 2 i).Nodup from
      List.filter_sublist.nodup (nd i)),same]
    exact (card_filter_add_card_filter_not ..).trans (List.toFinset_card_of_nodup (nd i))
  obtain ⟨rows,_,inside,pay,ready⟩ := AllCrossings.select nd ok (by decide) (by decide : 0 < 2) W
  change mass (starts src W 2) ≤ 128 * mass rows at pay
  have credit : M ≤ 512*mass rows := by omega
  exact .inr ⟨src,rows,sub,one,large,inside,credit,ready⟩

theorem Stage.lower (stage : Stage original src rows)
    (ss : ∀ i, (original i).Nodup) (free : HalfBridgeFree (Before original) 6)
    {out : Family n p} (part : ∀ i, (out i).Sublist (rows i)) :
    Support src out 6 ∧ Ready src out (mass original/p) 2 := by
  have nd i := (stage.source i).nodup (ss i)
  have inside i := (part i).trans (stage.kept i)
  refine ⟨⟨fun i _ _ e => listBefore_of_sublist (nd i) (inside i) e,?_,
    localOrderAdmissible_of_sublist (half := true) ss stage.source free⟩,?_⟩
  · intro i j x y ne xi xj yi yj
    exact stage.one ne ((inside i).subset xi) ((inside j).subset xj)
      ((inside i).subset yi) ((inside j).subset yj)
  intro i x on
  obtain ⟨u,l,S,walk,clean,len,hit,lt,dead,absent⟩ := stage.ready ((part i).subset on)
  refine ⟨u,l,S,walk,clean,len,hit,lt,?_,fun j z h => absent _ _ ((part j).subset h)⟩
  intro j m
  have e := (part j).length_le
  rw [dead j m] at e
  exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero e)

def price (b r : ℕ) := 8*(512*r*(4*b))^2

theorem Stage.covered (stage : Stage original src rows)
    (ss : ∀ i, (original i).Nodup) (free : HalfBridgeFree (Before original) 6)
    (hp : 0 < p) (long : p ≤ mass original) (pb : 0 < b)
    {K : Type*} [Fintype K] [DecidableEq K] (key : Fin p × Fin n → K)
    (many : mass rows ≤ r * mass (pool src rows (mass original/p) b key)) :
    Flat n p 6 (mass original) (price b r) := by
  have ns i := (stage.source i).nodup (ss i)
  have nd i := (stage.kept i).nodup (ns i)
  obtain ⟨out,part,pay,safe⟩ := cut nd pb (mass original/p) src key
  obtain ⟨base,ready⟩ := stage.lower ss free part
  refine LastArc.flat ns base (fun i => (part i).trans (stage.kept i)) ready hp long
    (sum_le_sum fun i _ => (stage.source i).length_le) ?_ safe
  rw [mul_assoc (512*r),mul_assoc 512]
  exact stage.active.trans (Nat.mul_le_mul_left _ (many.trans (Nat.mul_le_mul_left _ pay)))

end OnlineReachabilityPreservers.LastArc
