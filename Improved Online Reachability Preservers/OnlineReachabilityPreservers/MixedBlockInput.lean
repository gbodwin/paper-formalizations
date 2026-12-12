import OnlineReachabilityPreservers.MixedBlockObstruction
import OnlineReachabilityPreservers.HalfSixGridWitness

/-! A six-incidence cover measured entirely on the original rows. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.MixedBlock
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p L : ℕ} {rows kept : Fin p → List (Fin n)}

/-- All six incidences qualify for the ordered score test. The first
return lands at y, and an early-closing return lands later at w.
Only the six incidences of the first triangle need to be covered. -/
def DoubleCover (rows : Fin p → List (Fin n)) (D : Finset (Fin p × Fin n)) : Prop :=
  ∀ ⦃i a c : Fin p⦄ ⦃x y z : Fin n⦄, i ≠ a → i ≠ c → a ≠ c →
    Before rows i y x → Before rows a x z → Before rows c z y →
    triangle i a c x y z ⊆ cells (orderedScorePairs rows) →
    (∃ w, Before rows i y w ∧ RowEarlyStart rows i x w) →
    (triangle i a c x y z ∩ D).Nonempty

theorem later_landing {i : Fin p} {x y : Fin n} (hx : x ∈ gridMixed rows L i)
    (yx : Before rows i y x)
    (diff : (rows i).idxOf y / gridWidth L (rows i).length ≠
      (rows i).idxOf x / gridWidth L (rows i).length) :
    ∃ w, Before rows i y w ∧ RowEarlyStart rows i x w := by
  by_contra! no
  have le := rowStartRank_le (rows := rows) (RowEarlyStart rows i x) yx.1
    (fun w hw h => no w h hw)
  have back := Nat.div_le_div_right (c := gridWidth L (rows i).length) le
  rw [(mem_filter.mp hx).2.2.2] at back
  exact diff (le_antisymm (Nat.div_le_div_right yx.2.2.le) back)

theorem safe_after_cover {D : Finset (Fin p × Fin n)} (ss : ∀ i, (rows i).Nodup)
    (sub : ∀ i, (kept i).Sublist (rows i)) (cover : DoubleCover rows D) (L : ℕ) :
    Safe kept L (fun i => (gridMixed kept L i).filter fun x => (i,x) ∉ D) := by
  let T (i) := (gridMixed kept L i).filter fun x => (i,x) ∉ D
  have lift {j x y} (h : Before kept j x y) : Before rows j x y :=
    listBefore_of_sublist (ss j) (sub j) h
  intro i a c x y z ia ic ac W wi _ _ ix iy ax az cz cy yx xz zy cross _ _ _
  have inc : triangle i a c x y z ⊆ cells T := by
    simp only [triangle,insert_subset_iff,singleton_subset_iff,cell_mem]
    exact ⟨ix,iy,ax,az,cz,cy⟩
  have qual : cells T ⊆ cells (orderedScorePairs rows) := by
    rintro ⟨j,v⟩ h
    exact cell_mem.mpr (gridMixed_subset_orderedScorePairs ss sub L j (mem_filter.mp (cell_mem.mp h)).1)
  rw [← wi] at cross
  obtain ⟨w,yw,wx,B,C,u,pb,pc,xu,uw,lt⟩ := later_landing (mem_filter.mp ix).1 yx cross
  obtain ⟨⟨j,v⟩,hv⟩ := cover ia ic ac (lift yx) (lift xz) (lift zy) (inc.trans qual)
    ⟨w,lift yw,lift wx,B,C,u,pb,pc,lift xu,lift uw,lt⟩
  exact (mem_filter.mp (cell_mem.mp (inc (mem_inter.mp hv).1))).2 (mem_inter.mp hv).2

theorem of_double_cover {D : Finset (Fin p × Fin n)} (ss : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6) (cover : DoubleCover rows D)
    (cost : 40*D.card ≤ ∑ i, (rows i).length) : ¬ PersistentPacking rows := by
  let M := ∑ i, (rows i).length
  obtain ⟨S,sub,_,_,one,credit,safe⟩ := exists_half_six_row_endpoint_repair rows ss free
  have low : M ≤ 10*∑ i, (S i).length := (Nat.le_add_right M _).trans credit
  intro bad
  have many : (∑ i, (S i).length) < 2*∑ i, (gridMixed S (M/p) i).card :=
    bad.1 S sub one safe low
  let T (i) := (gridMixed S (M/p) i).filter fun x => (i,x) ∉ D
  have inside (i) : T i ⊆ (S i).toFinset := (filter_subset ..).trans (filter_subset ..)
  have few : 40*(∑ i, (T i).card) < M :=
    (bad.2 S sub one safe low).1 T inside (safe_after_cover ss sub cover _)
  have cut : cells (gridMixed S (M/p)) ⊆ D ∪ cells T := by
    rintro ⟨i,x⟩ h
    by_cases present : (i,x) ∈ D
    · exact mem_union_left _ present
    exact mem_union_right _ (cell_mem.mpr (mem_filter.mpr ⟨cell_mem.mp h,present⟩))
  have bound := (card_le_card cut).trans (card_union_le ..)
  rw [cell_count,cell_count] at bound
  change 40*D.card ≤ M at cost
  omega

end OnlineReachabilityPreservers.MixedBlock
