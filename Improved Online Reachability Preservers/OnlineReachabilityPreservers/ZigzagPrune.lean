import OnlineReachabilityPreservers.ZigzagFan

/-! Test clearance on the original paths, with eligibility restricted to sublists.
This is the two-maxima argument of Harbor.column.
Consequently at most one row beyond the first 2T can lack T clear predecessors. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.DescendingReturn
open Finset Detour
local notation "Before" => SourceAudit.BeforeIn
variable {p T n h : ℕ} {rows kept : Fin p → List (Fin n)}

open scoped Classical in
private noncomputable def pool (rows kept : Fin p → List (Fin n)) (z : Fin n) (j : Fin p) :=
  univ.filter fun c => z ∈ kept c ∧ c < j ∧ Arc.Clear rows c j z

open scoped Classical in
private noncomputable def poor (rows kept : Fin p → List (Fin n)) (T : ℕ) (z : Fin n) :=
  univ.filter fun j => z ∈ kept j ∧ (pool rows kept z j).card < T

private theorem column (free : HalfBridgeFree (Before rows) 6) (z : Fin n) :
    (poor rows kept T z).card ≤ 2*T+1 := by
  classical
  let B := poor rows kept T z
  by_cases hit : B.Nonempty
  · let j := B.max' hit
    have mj : j ∈ B := max'_mem _ _
    by_cases more : (B.erase j).Nonempty
    · let k := (B.erase j).max' more
      have mk : k ∈ B.erase j := max'_mem _ _
      have ne := (mem_erase.mp mk).1
      have sub : (B.erase j).erase k ⊆ pool rows kept z j ∪ pool rows kept z k := by
        intro c hc
        obtain ⟨ck,m⟩ := mem_erase.mp hc
        obtain ⟨cj,b⟩ := mem_erase.mp m
        have on := (mem_filter.mp (show c ∈ poor rows kept T z from b)).2.1
        obtain ⟨E,small,ok⟩ := Arc.exception free c z
        have lj : c < j := lt_of_le_of_ne (le_max' _ _ b) cj
        have lk : c < k := lt_of_le_of_ne (le_max' _ _ m) ck
        by_cases e : j ∈ E
        · have off : k ∉ E := fun a => ne (card_le_one.mp small k a j e)
          exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,on,lk,ok k lk off⟩)
        exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,on,lj,ok j lj e⟩)
      have bound := (card_le_card sub).trans (card_union_le ..)
      have a := (mem_filter.mp (show j ∈ poor rows kept T z from mj)).2.2
      have b := (mem_filter.mp (show k ∈ poor rows kept T z from (mem_erase.mp mk).2)).2.2
      change B.card ≤ _
      rw [card_erase_of_mem mk,card_erase_of_mem mj] at bound
      omega
    have zero := not_nonempty_iff_eq_empty.mp more
    have eq := card_erase_add_one mj
    rw [zero,card_empty] at eq
    change B.card ≤ _
    omega
  simp [show poor rows kept T z = ∅ from not_nonempty_iff_eq_empty.mp hit]

private theorem clip {pre : Fin p → List (Fin n)} (ss : ∀ i, (pre i).Nodup) (free : HalfBridgeFree (Before rows) 6) (T : ℕ) :
    ∃ kept : Fin p → List (Fin n), (∀ i, (kept i).Sublist (pre i)) ∧
      (∑ i, (pre i).length) ≤ (∑ i, (kept i).length) + n*(2*T+1) ∧
      ∀ j z, z ∈ kept j → T ≤ (pool rows pre z j).card := by
  classical
  let pack (z) := (poor rows pre T z).image (fun i => (i,z))
  let E := univ.biUnion pack
  have cost : E.card ≤ n*(2*T+1) := by
    apply card_biUnion_le.trans
    exact (sum_le_sum fun z _ => card_image_le.trans (column (kept := pre) (T := T) free z)).trans (by simp)
  refine ⟨erasePieceIncidences pre E,erasePieceIncidences_sublist pre E,
    (erasePieceIncidences_mass_add_loss ss univ E).symm.trans_le
      (Nat.add_le_add le_rfl ((card_le_card inter_subset_right).trans cost)),?_⟩
  intro j z hit
  obtain ⟨on,off⟩ := mem_erasePieceIncidences.mp hit
  by_contra! few
  exact off (mem_biUnion.mpr ⟨z,mem_univ _,mem_image.mpr
    ⟨j,mem_filter.mpr ⟨mem_univ _,on,few⟩,rfl⟩⟩)

def cost (n p h D L : ℕ) := n*(4*D+6*h+8)+p*L

theorem prune (ss : ∀ i, (rows i).Nodup) (ok : HalfBridgeFree (Before rows) 6) (h D L : ℕ) :
    ∃ kept : Fin p → List (Fin n), (∀ i, List.Sublist (kept i) (rows i)) ∧
      (∑ i, (rows i).length) ≤ (∑ i, (kept i).length) + cost n p h D L ∧
      ∀ i y, y ∈ kept i → Supply rows h D L i y := by
  classical
  obtain ⟨mid,sub,first,rich⟩ := Harbor.clip ss ok (D+1+h+1)
  rw [Fintype.card_fin] at first
  let pre i := (mid i).take ((mid i).length-L)
  have part (i) : (pre i).Sublist (mid i) := List.take_sublist ..
  have pay : (∑ i, (mid i).length) ≤ (∑ i, (pre i).length) + p*L := by
    have each (i : Fin p) (_ : i ∈ univ) : (mid i).length ≤ (pre i).length + L := by
      simp only [pre,List.length_take]; omega
    simpa [sum_add_distrib] using sum_le_sum each
  have nd (i) := (sub i).nodup (ss i)
  obtain ⟨out,inside,last,get⟩ := clip (fun i => (part i).nodup (nd i)) ok (D+2*h+1)
  refine ⟨out,fun i => ((inside i).trans (part i)).trans (sub i),?_,?_⟩
  · rw [show cost n p h D L = n*(2*(D+1+h+1)+1)+p*L+n*(2*(D+2*h+1)+1) by unfold cost; ring]
    omega
  intro i y hit
  let A := pool rows pre y i
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin (D+2*h+1)) (β := ↥A) (by simpa using get i y hit)
  refine ⟨f.trans (Function.Embedding.subtype _),fun d => ?_⟩
  let j := (f d).val
  obtain ⟨on,lt,clear⟩ := (mem_filter.mp (show j ∈ pool rows pre y i from (f d).property)).2
  have start := (part j).subset on
  have le := (List.mem_take_iff_idxOf_lt start).mp on
  obtain ⟨z,spec⟩ := Arc.interval (mid j) (nd j) (S := L)
    (a := (mid j).idxOf y+1) (by omega)
  refine ⟨lt,(sub j).subset start,clear,z,fun b => ⟨?_,rich _ _ (spec b).1⟩⟩
  change Before rows j y (z b)
  exact listBefore_of_sublist (paths := rows) (cut := mid) (ss j) (sub j)
    ⟨start,(spec b).1,by rw [(spec b).2]; omega⟩

/-- Count every distinct earlier point reached by a return of at most h
steps, even when those steps use rows later than the source. Only the
departure occurrence (i,y) must survive. -/
theorem all_pairs (ss : ∀ i, (rows i).Nodup) (ok : HalfBridgeFree (Before rows) (h+4))
    (large : 2 ≤ h) (D L : ℕ) :
    ∃ kept : Fin p → List (Fin n), (∀ i, List.Sublist (kept i) (rows i)) ∧
      (∑ i, (rows i).length) ≤ (∑ i, (kept i).length) + cost n p h D L ∧
      (pairs rows kept h).card * D * L * D ≤ (4*h)^2 * (keys rows kept h).card := by
  obtain ⟨out,sub,pay,rich⟩ := prune ss (fun _ le => ok (le.trans (by omega))) h D L
  exact ⟨out,sub,pay,expand ok large rich⟩

end OnlineReachabilityPreservers.DescendingReturn
