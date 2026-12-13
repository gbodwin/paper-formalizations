import OnlineReachabilityPreservers.NarrowBudgetVolume

/-! Count positions on the original paths. The two cuts reserve the
rows and the arrival vertices of one actual return per position.
No return has to survive the cuts. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.AllCrossings
open Finset Detour OrderedExpansion NarrowBudget
open HalfCrossing (Cross block)
local notation "Before" => SourceAudit.BeforeIn
variable {n p k W h : ℕ} {src kept : Fin p → List (Fin n)}
  {i j a c : Fin p} {x y z u v : Fin n}

open scoped Classical in
noncomputable def starts {V : Type} [LinearOrder V] (rows : Fin p → List V)
    (W h : ℕ) (i : Fin p) :=
  (rows i).filter fun x => decide (Cross rows W i x h)

theorem mem_starts {V : Type} [LinearOrder V] {rows : Fin p → List V} {x : V} :
    x ∈ starts rows W h i ↔ x ∈ rows i ∧ Cross rows W i x h := by
  classical
  simp [starts]

def Ready (src kept : Fin p → List (Fin n)) (W h : ℕ) :=
  ∀ ⦃i x⦄, x ∈ kept i → ∃ y b S,
    Guarded src (fun _ z => z ∈ (S : Finset (Fin n))) x y b ∧ b.Nodup ∧ b.length ≤ h ∧
    y ∈ src i ∧ block src W i y < block src W i x ∧
    (∀ j ∈ b, kept j = []) ∧ (∀ j z, z ∈ kept j → z ∉ S)

theorem choose_return (src : Fin p → List (Fin n)) (W h : ℕ) (i : Fin p) (x : Fin n) :
    ∃ (y : Fin n) (b : List (Fin p)) (S : Finset (Fin n)), i ∉ b ∧ x ∉ S ∧ S.card ≤ h ∧ b.length ≤ h ∧
      (Cross src W i x h → Guarded src (fun _ z => z ∈ S) x y b ∧ b.Nodup ∧
        y ∈ src i ∧ block src W i y < block src W i x) := by
  by_cases hit : Cross src W i x h
  · obtain ⟨y,a,path,nd,off,len,on,earlier⟩ := hit
    obtain ⟨b,S,sub,avoid,size,walk⟩ := path.reserve_vertices
    exact ⟨y,b,S,fun m => off (sub.subset m),avoid,size.trans len,sub.length_le.trans len,
      fun _ => ⟨walk,sub.nodup nd,on,earlier⟩⟩
  exact ⟨x,[],∅,by simp,by simp,by simp,by simp,fun ok => (hit ok).elim⟩

theorem select (ss : ∀ i, (src i).Nodup) (free : HalfBridgeFree (Before src) k)
    (low : 3 ≤ k) (pos : 0 < h) (W : ℕ) :
    ∃ kept, Support src kept k ∧ (∀ i, (kept i).Sublist (src i)) ∧
      (∑ i, (starts src W h i).length) ≤ 2 * (4*h)^2 * ∑ i, (kept i).length ∧
      Ready src kept W h := by
  classical
  let all := starts src W h
  have sub (i) : (all i).Sublist (src i) := List.filter_sublist
  have nd i := (sub i).nodup (ss i)
  have ok : HalfBridgeFree (Before all) k :=
    localOrderAdmissible_of_sublist (half := true) ss sub free
  let core := removeOppositeIntersections all
  have inc := removeOppositeIntersections_sublist all
  have cost := removeOppositeIntersections_mass nd ok low
  choose y b S spec using choose_return src W h
  obtain ⟨mid,part,left,dead⟩ := cut_incidence Prod.fst
    (fun i => (inc i).nodup (nd i)) pos (fun e => (b e.1 e.2).toFinset)
    (fun e m => (spec _ _).1 (List.mem_toFinset.mp m))
    (fun e => (List.toFinset_card_le _).trans (spec _ _).2.2.2.1)
  obtain ⟨kept,inside,right,avoid⟩ := cut_incidence Prod.snd
    (fun i => (part i).nodup ((inc i).nodup (nd i))) pos (fun e => S e.1 e.2)
    (fun e => (spec _ _).2.1) (fun e => (spec _ _).2.2.1)
  have within i := (inside i).trans (part i)
  have under i := (within i).trans (inc i)
  have incl i := (under i).trans (sub i)
  refine ⟨kept,⟨fun i _ _ e => listBefore_of_sublist (ss i) (incl i) e,?_,free⟩,incl,?_,?_⟩
  · intro i j x z ne a c d e
    exact removeOppositeIntersections_unique nd ok (by omega) ne ((within i).subset a)
      ((within j).subset c) ((within i).subset d) ((within j).subset e)
  · refine cost.trans ((Nat.mul_le_mul_left _ (left.trans (Nat.mul_le_mul_left _ right))).trans_eq ?_)
    ring
  intro i x m
  obtain ⟨walk,simple,on,lt⟩ := (spec i x).2.2.2.2 (mem_starts.mp ((under i).subset m)).2
  refine ⟨_,_,_,walk,simple,(spec i x).2.2.2.1,on,lt,?_,avoid i x m⟩
  intro j mem
  apply List.eq_nil_iff_forall_not_mem.mpr
  exact fun z on => dead i x ((inside i).subset m) j z ((inside j).subset on)
    (List.mem_toFinset.mpr mem)

end OnlineReachabilityPreservers.AllCrossings
