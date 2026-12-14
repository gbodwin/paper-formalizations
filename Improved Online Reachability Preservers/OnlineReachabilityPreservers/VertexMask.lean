import OnlineReachabilityPreservers.VertexCollision

/-! Respect the original order of occurrences. Outside the selected set
we can keep the entire first block, paying precisely for the excess. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.VertexTrace
open Detour DescendingReturn Finset
variable {n p w : ℕ} {rows : Fin p → List (Fin n)} {S : Finset (Fin n)}

def labels (rows : Fin p → List (Fin n)) (x : Fin n) :=
  occurrences (fun i => (rows i).toFinset) x

def late (rows : Fin p → List (Fin n)) (w : ℕ) (x : Fin n) :=
  (labels rows x).filter fun i => w ≤ (predecessors (labels rows x) i).card

def mask (rows : Fin p → List (Fin n)) (w : ℕ) (S : Finset (Fin n)) :=
  (univ \ S).biUnion fun x => (late rows w x).image fun i => (i,x)

def excess (rows : Fin p → List (Fin n)) (w : ℕ) (S : Finset (Fin n)) :=
  ∑ x ∈ univ \ S, ((labels rows x).card - w)

theorem late_bound (x : Fin n) :
    (late rows w x).card ≤ (labels rows x).card - w := by
  let A := labels rows x
  let r (i) := (predecessors A i).card
  have lt (i) (m : i ∈ A) : r i < A.card := by
    apply card_lt_card
    exact ⟨filter_subset _ _,fun bad => (lt_irrefl i) (mem_filter.mp (bad m)).2⟩
  rw [← card_range (A.card - w)]
  apply card_le_card_of_injOn (fun i => r i - w)
  · intro i hi
    obtain ⟨on,le⟩ := mem_filter.mp hi
    have := lt i on
    change w ≤ r i at le
    exact mem_range.mpr (show r i - w < A.card - w by omega)
  intro i hi j hj eq
  obtain ⟨mi,li⟩ := mem_filter.mp hi
  obtain ⟨mj,lj⟩ := mem_filter.mp hj
  change w ≤ r i at li
  change w ≤ r j at lj
  change r i - w = r j - w at eq
  exact predecessor_count_injective A mi mj (show r i = r j by omega)

theorem mask_bound : (mask rows w S).card ≤ excess rows w S :=
  card_biUnion_le.trans (sum_le_sum fun x _ => card_image_le.trans (late_bound x))

theorem block_zero {i : Fin p} {x : ListVertexBlockIndex rows w}
    (hit : x ∈ splitListVertices rows w i)
    (off : (i,x.fst) ∉ mask rows w S) (out : x.fst ∉ S) : x.snd.val = 0 := by
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hit
  change (predecessors (labels rows v.val) i).card / w = 0
  apply Nat.div_eq_of_lt
  by_contra! le
  exact off (mem_biUnion.mpr ⟨v.val,mem_sdiff.mpr ⟨mem_univ _,out⟩,mem_image.mpr
    ⟨i,mem_filter.mpr ⟨mem_occurrences.mpr (List.mem_toFinset.mpr v.property),le⟩,rfl⟩⟩)

end OnlineReachabilityPreservers.VertexTrace
