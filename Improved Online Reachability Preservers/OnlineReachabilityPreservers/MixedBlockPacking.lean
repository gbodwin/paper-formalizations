import OnlineReachabilityPreservers.MixedBlockGuard
import OnlineReachabilityPreservers.HalfSixIntervalPacking

/-! Disjoint six-cell supports from the mixed portion of the repaired rows. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.MixedBlock
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p L : ℕ} {rows : Fin p → List (Fin n)}

def cells (T : Fin p → Finset (Fin n)) :=
  univ.biUnion fun i => (T i).image (Prod.mk i)

theorem cell_mem {T : Fin p → Finset (Fin n)} {i : Fin p} {x : Fin n} :
    (i,x) ∈ cells T ↔ x ∈ T i := by
  simp [cells]

theorem cell_count (T : Fin p → Finset (Fin n)) : (cells T).card = ∑ i, (T i).card := by
  unfold cells
  rw [card_biUnion]
  · exact sum_congr rfl fun _ _ => card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
  intro i _ j _ ne
  apply disjoint_left.mpr
  intro v hi hj
  obtain ⟨x,_,rfl⟩ := mem_image.mp hi
  obtain ⟨y,_,eq⟩ := mem_image.mp hj
  exact ne (Prod.mk.inj eq).1.symm

def triangle (i a c : Fin p) (x y z : Fin n) : Finset (Fin p × Fin n) :=
  {(i,x),(i,y),(a,x),(a,z),(c,z),(c,y)}

def Pattern (rows : Fin p → List (Fin n)) (L : ℕ) (e : Finset (Fin p × Fin n)) : Prop :=
  e ⊆ cells (gridMixed rows L) ∧
  ∃ i a c x y z W, e = triangle i a c x y z ∧ i ≠ a ∧ i ≠ c ∧ a ≠ c ∧
    gridWidth L (rows i).length = W ∧ gridWidth L (rows a).length = W ∧
    gridWidth L (rows c).length = W ∧
    Before rows i y x ∧ Before rows a x z ∧ Before rows c z y ∧
    (rows i).idxOf y / W ≠ (rows i).idxOf x / W ∧
    (rows a).idxOf x / W = (rows a).idxOf z / W ∧
    (rows c).idxOf z / W = (rows c).idxOf y / W ∧
    (∃ b : Bridge (Before rows) 1, b.UsesReturnInterval i y x)

theorem Pattern.size {e} (h : Pattern rows L e) : e.card = 6 := by
  obtain ⟨_,i,a,c,x,y,z,_,rfl,ia,ic,ac,_,_,_,yx,xz,zy,_⟩ := h
  have xy := (listBefore_ne yx).symm
  have ux := listBefore_ne xz
  have uy := listBefore_ne zy
  simp [triangle,card_insert_of_notMem,ia,ic,ac,xy,ux,uy]

theorem pack_or_keep (rows : Fin p → List (Fin n)) (L : ℕ) :
    ∃ B : Finset (Finset (Fin p × Fin n)), (∀ e ∈ B, Pattern rows L e) ∧
      (B : Set (Finset (Fin p × Fin n))).PairwiseDisjoint id ∧
      ∃ T : Fin p → Finset (Fin n), (∀ i, T i ⊆ gridMixed rows L i) ∧ Safe rows L T ∧
        (∑ i, (gridMixed rows L i).card) ≤ 6*B.card + ∑ i, (T i).card := by
  classical
  let F := univ.filter (Pattern rows L)
  have spec : ∀ e ∈ F, Pattern rows L e := fun _ h => (mem_filter.mp h).2
  obtain ⟨B,sub,disj,_,hit,cost⟩ := exists_maximum_disjoint_pattern_packing F 6
    (fun e he => card_pos.mp (by rw [(spec e he).size]; decide)) (fun e he => (spec e he).size.le)
  let D := B.biUnion id
  let T (i) := (gridMixed rows L i).filter fun x => (i,x) ∉ D
  have inside (i) : T i ⊆ gridMixed rows L i := filter_subset ..
  refine ⟨B,fun e he => spec e (sub he),disj,T,inside,?_,?_⟩
  · intro i a c x y z ia ic ac W wi wa wc ix iy ax az cz cy yx xz zy cross first last interval
    have inc : triangle i a c x y z ⊆ cells T := by
      simp only [triangle,insert_subset_iff,singleton_subset_iff,cell_mem]
      exact ⟨ix,iy,ax,az,cz,cy⟩
    have pat : Pattern rows L (triangle i a c x y z) := by
      refine ⟨inc.trans ?_,i,a,c,x,y,z,W,rfl,ia,ic,ac,wi,wa,wc,yx,xz,zy,cross,first,last,interval⟩
      rintro ⟨j,v⟩ h
      exact cell_mem.mpr (inside j (cell_mem.mp h))
    obtain ⟨⟨j,v⟩,hv⟩ := hit _ (mem_filter.mpr ⟨mem_univ _,pat⟩)
    exact (mem_filter.mp (cell_mem.mp (inc (mem_inter.mp hv).1))).2 (mem_inter.mp hv).2
  have cover : cells (gridMixed rows L) ⊆ D ∪ cells T := by
    rintro ⟨i,x⟩ h
    by_cases present : (i,x) ∈ D
    · exact mem_union_left _ present
    exact mem_union_right _ (cell_mem.mpr (mem_filter.mpr ⟨cell_mem.mp h,present⟩))
  rw [← cell_count,← cell_count]
  exact (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_right cost _))

end OnlineReachabilityPreservers.MixedBlock
