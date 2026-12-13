import OnlineReachabilityPreservers.CrossingCount
import OnlineReachabilityPreservers.LedgerSplit
import OnlineReachabilityPreservers.LedgerTrim

/-! Erase the starting incidences of returns into earlier blocks.
This suffices for exclusion through five more than the return radius. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Crossing
open Finset Detour MixedBlock OnlineReachabilityPreservers.Span
local notation "Before" => SourceAudit.BeforeIn
variable {n p W h : ℕ} {src : Fin p → List (Fin n)}

noncomputable def cost (src : Fin p → List (Fin n)) (W r : ℕ) :=
  ∑ i, (starts src W r i).length

theorem split (ss : ∀ i, (src i).Nodup) (free : BridgeFree (Before src) (h+5))
    (large : 2 ≤ h) (W : ℕ) :
    ∃ pieces : ListBlockIndex src W → List (Fin n),
      (∀ j, (pieces j).Sublist (splitListPaths src W j)) ∧
      BridgeFree (Before pieces) (h+5) ∧
      (∑ j, (pieces j).length) + cost src W h = ∑ i, (src i).length := by
  classical
  let T i := (src i).toFinset \ (starts src W h i).toFinset
  let pieces := marked src W T
  have sub (j) : (pieces j).Sublist (splitListPaths src W j) := List.filter_sublist
  refine ⟨pieces,sub,?_,?_⟩
  · have step {j x y} (s : Before pieces j x y) : Before src j.fst x y :=
      (splitListPaths_disjointContiguousPieces src W).project ss
        (listBefore_of_sublist (List.filter_sublist.nodup (ss j.fst)) (sub j) s)
    let parent (j : ListBlockIndex src W) := j.fst
    apply fullBridgeFree_of_short_parent_returns parent (fun {_ _ _} => step)
      (fun {i j _} ne same a b => splitListPaths_disjoint ne same
        ((sub i).subset a) ((sub j).subset b)) _ free (by omega)
    intro i j d ne same short v a other inj left right rev chain
    have path := Route.of_fin (rows := src) v (parent ∘ a) (fun t => step (chain t))
    obtain ⟨on,cx,m⟩ := mem_marked.mp left
    obtain ⟨_,cy,_⟩ := mem_marked.mp right
    apply (mem_sdiff.mp m).2
    apply List.mem_toFinset.mpr
    apply mem_starts.mpr
    refine ⟨on,_,_,path,List.nodup_ofFn.mpr inj,?_,by rw [List.length_ofFn];omega,rev.1,?_⟩
    · intro hit
      obtain ⟨t,e⟩ := List.mem_ofFn.mp hit
      exact other t e.symm
    have le : block src W i.fst (v (Fin.last d)) ≤ block src W i.fst (v 0) :=
      Nat.div_le_div_right rev.2.2.le
    refine lt_of_le_of_ne le ?_
    intro eq
    apply ne
    rcases i with ⟨i,u⟩
    rcases j with ⟨j,w⟩
    change i = j at same
    subst j
    exact congrArg (fun z => (⟨i,z⟩ : ListBlockIndex src W))
      (Fin.ext (cx.symm.trans (eq.symm.trans cy)))
  change (∑ j : Σ i : Fin p, Fin (blockCount (src i).toFinset W),
    (pieces j).length) + (∑ i, (starts src W h i).length) = _
  rw [Fintype.sum_sigma,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have subset : (starts src W h i).toFinset ⊆ (src i).toFinset :=
    fun x m => List.mem_toFinset.mpr (mem_starts.mp (List.mem_toFinset.mp m)).1
  have total := MixedBlock.mass (src i) (ss i) (T i) sdiff_subset W
  have nd : (starts src W h i).Nodup := List.filter_sublist.nodup (ss i)
  exact (congrArg₂ (· + ·) total (List.toFinset_card_of_nodup nd).symm).trans
    ((card_sdiff_add_card_eq_card subset).trans (List.toFinset_card_of_nodup (ss i)))

theorem clean (ss : ∀ i, (src i).Nodup) (free : BridgeFree (Before src) (h+5))
    (large : 2 ≤ h) (hn : 0 < n) (hp : 0 < p)
    (dense : 8*n ≤ ∑ i, (src i).length) (long : p ≤ ∑ i, (src i).length)
    (small : let M := ∑ i, (src i).length
             10*cost src (4*M/p) h ≤ M) :
    let M := ∑ i, (src i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ out : Fin q → List (Fin v),
      (∀ j, (out j).Nodup) ∧ BridgeFree (Before out) (h+5) ∧
      M ≤ 16*(∑ j, (out j).length) ∧ (∑ j, (out j).length) ≤ M ∧ frozenListCaps n p M out := by
  intro M
  have room : 3*M ≤ p*(4*M/p) := by
    have a := Nat.lt_mul_div_succ (4*M) hp
    rw [mul_add,mul_one] at a
    change p ≤ M at long
    omega
  have pos : 0 < 4*M/p := Nat.div_pos (by change p ≤ M at long; omega) hp
  obtain ⟨pieces,sub,ok,total⟩ := split ss free large (4*M/p)
  apply Ledger.trim ss hn hp dense long le_rfl room pieces
    (fun j => (sub j).nodup (List.filter_sublist.nodup (ss j.fst))) ok
    (fun j => (sub j).length_le.trans (localPathBlock_length _ (ss _) pos _))
  · exact (Nat.le_add_right _ _).trans_eq total
  change 9*M ≤ 10*(∑ j, (pieces j).length)
  change 10*cost src (4*M/p) h ≤ M at small
  change (∑ j, (pieces j).length) + cost src (4*M/p) h = M at total
  omega

end OnlineReachabilityPreservers.Crossing
