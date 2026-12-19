import OnlineReachabilityPreservers.FoldVolume

/-! Keep a fraction of all crossing positions. First put the chosen
returns outside the selection, then remove short cycles inside it. -/
set_option autoImplicit false
noncomputable section
namespace OnlineReachabilityPreservers.Fold
open Finset Detour OnlineReachabilityPreservers.Span
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p k r W : ℕ} {rows : Fin p → List (Fin n)}

def hits (rows : Fin p → List (Fin n)) (W r : ℕ) (i : Fin p) :=
  (rows i).filter fun x => Cross rows W i x r

theorem reserve (ss : ∀ i, (rows i).Nodup) (pos : 0 < r) (W : ℕ) :
    ∃ kept : Fin p → List (Fin n), (∀ i, (kept i).Sublist (rows i)) ∧
      (∑ i, (hits rows W r i).length) ≤ 4*r*∑ i, (kept i).length ∧
      Outside rows W r (fun i => (kept i).toFinset) := by
  have take (i) (x : Fin n) : ∃ (y : Fin n) (a : List (Fin p)), i ∉ a ∧ a.length ≤ r ∧
      (x ∈ hits rows W r i → Route rows x y a ∧ a.Nodup ∧ y ∈ rows i ∧
        block rows W i y < block rows W i x) := by
    by_cases hx : Cross rows W i x r
    · obtain ⟨y,a,f,nd,off,len,on,lt⟩ := hx
      exact ⟨y,a,off,len,fun _ => ⟨f,nd,on,lt⟩⟩
    exact ⟨x,[],by simp,by simp,fun h => (hx (of_decide_eq_true (List.mem_filter.mp h).2)).elim⟩
  choose y a spec using take
  let bad (e : Fin p × Fin n) := (a e.1 e.2).toFinset
  have nd (i) : (hits rows W r i).Nodup := List.filter_sublist.nodup (ss i)
  obtain ⟨kept,sub,mass,cut⟩ := cut_incidence Prod.fst nd pos bad
    (fun e m => (spec e.1 e.2).1 (List.mem_toFinset.mp m))
    (fun e => (List.toFinset_card_le _).trans (spec e.1 e.2).2.1)
  refine ⟨kept,fun i => (sub i).trans List.filter_sublist,mass,?_⟩
  intro i x hx
  have on := List.mem_toFinset.mp hx
  obtain ⟨path,simple,live,low⟩ := (spec i x).2.2 ((sub i).subset on)
  refine ⟨_,_,path,simple,(spec i x).2.1,live,low,?_⟩
  intro j hit
  exact eq_empty_iff_forall_notMem.mpr fun z m =>
    cut i x on j z (List.mem_toFinset.mp m) (List.mem_toFinset.mpr hit)

theorem select (ss : ∀ i, (rows i).Nodup) (pos : 0 < r) (low : 7 ≤ k)
    (free : BridgeFree (Before rows) k) (W : ℕ) :
    ∃ kept : Fin p → List (Fin n), (∀ i, (kept i).Sublist (rows i)) ∧ Context rows kept k ∧
      (∑ i, (hits rows W r i).length) ≤ 256*r*∑ i, (kept i).length ∧
      Outside rows W r (fun i => (kept i).toFinset) := by
  obtain ⟨mid,sm,cost,out⟩ := reserve ss pos W
  have nd (i) := (sm i).nodup (ss i)
  have ok : BridgeFree (Before mid) k :=
    localOrderAdmissible_of_sublist (paths := rows) (kept := mid) (half := false) ss sm free
  obtain ⟨kept,sk,mass,cycle⟩ := eliminate_cycles mid nd (by decide : 0 < 2)
    (fun _ le => ok (by omega))
  have sub i := (sk i).trans (sm i)
  have legal : BridgeFree (Before kept) k :=
    localOrderAdmissible_of_sublist (paths := rows) (kept := kept) (half := false) ss sub free
  have one := cycle.unique (by decide) (fun _ le => legal (by omega))
  refine ⟨kept,sub,⟨⟨one,cycle,legal,low⟩,free,fun {i _ _} => listBefore_of_sublist (ss i) (sub i)⟩,?_,?_⟩
  · refine cost.trans ((Nat.mul_le_mul_left (4*r) mass).trans_eq ?_)
    ring
  have incl i : (kept i).toFinset ⊆ (mid i).toFinset :=
    fun _ h => List.mem_toFinset.mpr ((sk i).subset (List.mem_toFinset.mp h))
  intro i x hx
  obtain ⟨y,a,q,d,l,t,b,off⟩ := out i x (incl i hx)
  exact ⟨y,a,q,d,l,t,b,fun j m => subset_empty.mp ((incl j).trans_eq (off j m))⟩

end OnlineReachabilityPreservers.Fold
