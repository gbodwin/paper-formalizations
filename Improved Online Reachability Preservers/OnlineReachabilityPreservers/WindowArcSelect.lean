import OnlineReachabilityPreservers.WindowArcBudget

/-! Select positions at which a return to an earlier block crosses
at least one specified rank. The ranks are chosen on the input lists. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.LastArc
open Finset Detour OrderedExpansion NarrowBudget HalfCrossing AllCrossings
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {src rows : Fin p → List (Fin n)}
  {i j a c b : Fin p} {x y z w u v t m : Fin n}
open Comparison RowBand
open scoped Classical

def Spans (src : Family n p) (Q : Fin p → Finset ℕ) (i : Fin p) (x y : Fin n) :=
  ∃ q ∈ Q i, (src i).idxOf y < q ∧ q ≤ (src i).idxOf x

def Reaches (src : Family n p) (Q : Fin p → Finset ℕ) (W : ℕ) (i : Fin p) (x : Fin n) :=
  ∃ y a, Route src x y a ∧ a.Nodup ∧ i ∉ a ∧ a.length ≤ 2 ∧
    y ∈ src i ∧ block src W i y < block src W i x ∧ Spans src Q i x y

noncomputable def returning (src : Family n p) (Q : Fin p → Finset ℕ) (W : ℕ) (i : Fin p) :=
  (src i).filter fun x => decide (Reaches src Q W i x)

theorem mem_returning {Q : Fin p → Finset ℕ} :
    x ∈ returning src Q W i ↔ x ∈ src i ∧ Reaches src Q W i x := by
  simp [returning]

theorem reserve (src : Family n p) (Q : Fin p → Finset ℕ) (W : ℕ) (i : Fin p) (x : Fin n) :
    ∃ (y : Fin n) (b : List (Fin p)) (S : Finset (Fin n)), i ∉ b ∧ x ∉ S ∧ S.card ≤ 2 ∧
    b.length ≤ 2 ∧ (Reaches src Q W i x →
    Guarded src (fun _ z => z ∈ S) x y b ∧ b.Nodup ∧
      y ∈ src i ∧ block src W i y < block src W i x ∧ Spans src Q i x y) := by
  by_cases hit : Reaches src Q W i x
  · obtain ⟨y,a,path,nd,off,len,on,earlier,spans⟩ := hit
    obtain ⟨b,S,sub,avoid,size,walk⟩ := path.reserve_vertices
    exact ⟨y,b,S,fun m => off (sub.subset m),avoid,size.trans len,sub.length_le.trans len,
      fun _ => ⟨walk,sub.nodup nd,on,earlier,spans⟩⟩
  exact ⟨x,[],∅,by simp,by simp,by simp,by simp,fun ok => (hit ok).elim⟩

theorem select_returns (ss : ∀ i, (src i).Nodup) (free : HalfBridgeFree (Before src) 6)
    (Q : Fin p → Finset ℕ) (W : ℕ) :
    ∃ kept, Support src kept 6 ∧ (∀ i, (kept i).Sublist (returning src Q W i)) ∧
      mass (returning src Q W) ≤ 128*mass kept ∧ Ready src kept W 2 ∧
      mass kept ≤ touched src kept Q := by
  let all := returning src Q W
  have sub (i) : (all i).Sublist (src i) := List.filter_sublist
  have nd i := (sub i).nodup (ss i)
  have ok : HalfBridgeFree (Before all) 6 :=
    localOrderAdmissible_of_sublist (half := true) ss sub free
  have cost := removeOppositeIntersections_mass nd ok (by decide : 3 ≤ 6)
  have inc := removeOppositeIntersections_sublist all
  choose y b S spec using reserve src Q W
  obtain ⟨mid,part,left,dead⟩ := cut_incidence Prod.fst
    (fun i => (inc i).nodup (nd i)) (by decide : 0 < 2) (fun e => (b e.1 e.2).toFinset)
    (fun e m => (spec _ _).1 (List.mem_toFinset.mp m))
    (fun e => (List.toFinset_card_le _).trans (spec _ _).2.2.2.1)
  obtain ⟨kept,inside,right,avoid⟩ := cut_incidence Prod.snd
    (fun i => (part i).nodup ((inc i).nodup (nd i))) (by decide : 0 < 2) (fun e => S e.1 e.2)
    (fun e => (spec _ _).2.1) (fun e => (spec _ _).2.2.1)
  have within i := (inside i).trans (part i)
  have under i := (within i).trans (inc i)
  have incl i := (under i).trans (sub i)
  have gone (i x) (m : x ∈ kept i) (j) (mem : j ∈ b i x) : kept j = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    exact fun z on => dead i x ((inside i).subset m) j z ((inside j).subset on)
      (List.mem_toFinset.mpr mem)
  refine ⟨kept,⟨fun i _ _ e => listBefore_of_sublist (ss i) (incl i) e,?_,free⟩,under,?_,?_,?_⟩
  · intro i j x z ne a c d e
    exact removeOppositeIntersections_unique nd ok (by decide) ne ((within i).subset a)
      ((within j).subset c) ((within i).subset d) ((within j).subset e)
  · refine cost.trans ((Nat.mul_le_mul_left _ (left.trans (Nat.mul_le_mul_left _ right))).trans_eq ?_)
    unfold mass
    ring
  · intro i x m
    obtain ⟨walk,simple,on,lt,_⟩ := (spec i x).2.2.2.2 (mem_returning.mp ((under i).subset m)).2
    exact ⟨_,_,_,walk,simple,(spec i x).2.2.2.1,on,lt,gone i x m,avoid i x m⟩
  · apply sum_le_sum
    intro i _
    rw [← List.toFinset_card_of_nodup ((incl i).nodup (ss i))]
    apply card_le_card
    intro x hit
    have m := List.mem_toFinset.mp hit
    obtain ⟨walk,simple,on,lt,q,inQ,lo,hi⟩ :=
      (spec i x).2.2.2.2 (mem_returning.mp ((under i).subset m)).2
    have step : Before src i (y i x) x := ⟨on,(incl i).subset m,lo.trans_le hi⟩
    have path : Guarded src (fun _ z => ∀ j, z ∉ kept j) x (y i x) (b i x) :=
      walk.mono (fun {_ _ _} h => h) fun _ z h j live => avoid i x m j z live h
    have off := (unseen_last path).resolve_left (listBefore_ne step).symm
    exact mem_filter.mpr ⟨hit,q,inQ,_,⟨m,step,off i,_,path,simple,(spec i x).2.2.2.1,
      gone i x m⟩,lo,hi⟩

end OnlineReachabilityPreservers.LastArc
