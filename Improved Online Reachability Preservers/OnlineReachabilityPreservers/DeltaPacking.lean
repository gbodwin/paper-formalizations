import OnlineReachabilityPreservers.DeltaClean
import OnlineReachabilityPreservers.MixedBlockPacking

/-! A necessary packing of unprotected turns for failure of cleaning. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Delta
open Finset MixedBlock River
local notation "Before" => SourceAudit.BeforeIn
variable {n p M W : ℕ} {rows : Fin p → List (Fin n)} {T : Fin p → Finset (Fin n)}
  {S : Finset (Fin p)} {P : Fin p} {u x y v : Fin n}

def four (P : Fin p) (u x y v : Fin n) : Finset (Fin p × Fin n) :=
  {(P,u),(P,x),(P,y),(P,v)}

def Bad (rows : Fin p → List (Fin n)) (W : ℕ) (S : Finset (Fin p))
    (e : Finset (Fin p × Fin n)) : Prop :=
  ∃ i u x y v, e = four i u x y v ∧ Turn rows W (fun j => (rows j).toFinset) i u x y v ∧
    ¬ Shield rows S i u v

theorem Bad.size {e} (b : Bad rows W S e) : e.card = 4 := by
  obtain ⟨i,a,b,c,d,rfl,t,_⟩ := b
  have cd := t.low.2.2
  have da := t.between.2.2
  have ab := t.high.2.2
  have off {r s} (lt : (rows i).idxOf r < (rows i).idxOf s) : s ≠ r :=
    fun eq => lt.ne (congrArg (rows i).idxOf eq.symm)
  simp [four,card_insert_of_notMem,(off ab).symm,off (cd.trans da),off da,
    off (cd.trans (da.trans ab)),off (da.trans ab),(off cd).symm]

theorem pack (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (W : ℕ) (S : Finset (Fin p)) :
    ∃ D : Finset (Finset (Fin p × Fin n)), (∀ e ∈ D, Bad rows W S e) ∧
      (D : Set (Finset (Fin p × Fin n))).PairwiseDisjoint id ∧
      ∃ U : Fin p → Finset (Fin n), (∀ i, U i ⊆ (rows i).toFinset) ∧ Ready rows W S U ∧
        (∑ i, (rows i).length) ≤ 4*D.card + ∑ i, (U i).card := by
  classical
  let F := univ.filter (Bad rows W S)
  have why : ∀ e ∈ F, Bad rows W S e := fun _ h => (mem_filter.mp h).2
  obtain ⟨D,sub,disj,_,hits,cost⟩ := exists_maximum_disjoint_pattern_packing F 4
    (fun e he => card_pos.mp (by rw [(why e he).size]; decide)) (fun e he => (why e he).size.le)
  let A := D.biUnion id
  let U (i) := (rows i).toFinset.filter fun z => (i,z) ∉ A
  have part (i) : U i ⊆ (rows i).toFinset := filter_subset ..
  refine ⟨D,fun e he => why _ (sub he),disj,U,part,?_,?_⟩
  · intro i a b c d t
    obtain ⟨ma,mb,mc,md⟩ := t.marked
    by_contra bad
    have old : Turn rows W (fun j => (rows j).toFinset) i a b c d :=
      {t with marked := ⟨part i ma,part i mb,part i mc,part i md⟩}
    have on : four i a b c d ∈ F :=
      mem_filter.mpr ⟨mem_univ _,i,a,b,c,d,rfl,old,bad⟩
    have inside : four i a b c d ⊆ cells U := by
      simp only [four,insert_subset_iff,singleton_subset_iff,cell_mem]
      exact ⟨ma,mb,mc,md⟩
    obtain ⟨⟨j,z⟩,h⟩ := hits _ on
    exact (mem_filter.mp (cell_mem.mp (inside (mem_inter.mp h).1))).2 (mem_inter.mp h).2
  have cover : cells (fun i => (rows i).toFinset) ⊆ A ∪ cells U := by
    rintro ⟨i,z⟩ h
    by_cases present : (i,z) ∈ A
    · exact mem_union_left _ present
    exact mem_union_right _ (cell_mem.mpr (mem_filter.mpr ⟨cell_mem.mp h,present⟩))
  have bound := (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_right cost _))
  simpa only [cell_count,List.toFinset_card_of_nodup (ss _)] using bound

theorem obstruction (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) 8)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length) (fail : ¬ Result n p (∑ i, (rows i).length))
    {thin : Fin p → List (Fin n)} (part : ∀ i, (thin i).Sublist (rows i))
    (frame : Frame thin (4*(∑ i, (rows i).length)/p) S) :
    let M := ∑ i, (rows i).length
    ∃ D : Finset (Finset (Fin p × Fin n)), (∀ e ∈ D, Bad thin (4*M/p) S e) ∧
      (D : Set (Finset (Fin p × Fin n))).PairwiseDisjoint id ∧ 50*(∑ i, (thin i).length) < 33*M + 200*D.card := by
  intro M
  obtain ⟨D,ok,disj,U,sub,ready,credit⟩ := pack thin
    (fun i => (part i).nodup (ss i)) (4*M/p) S
  have few : 50*(∑ i, (U i).card) < 33*M := lt_of_not_ge fun many =>
    fail (indexed ss free hn hp dense long part frame sub ready many)
  exact ⟨D,ok,disj,by omega⟩

end OnlineReachabilityPreservers.Delta
