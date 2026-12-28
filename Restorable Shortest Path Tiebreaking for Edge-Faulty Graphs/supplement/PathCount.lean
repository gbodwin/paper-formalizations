import Observation

namespace IndependentObservation
open RestorableShortestPaths AppendixTree Comb

/-- A length-k prefix consists of r spine steps, then steps labeled false. -/
def segment (k r : ℕ) : Node := List.replicate r true ++ List.replicate (k-r) false

theorem take_block {d : ℕ} (i : Fin d) (k : ℕ) (hk : k < d) :
    (block i).take k = segment k (min k i.val) := by
  have h : d-i.val = d-(i.val+1)+1 := by omega
  have eq : block i = List.replicate i.val true ++ List.replicate (d-i.val) false := by
    rw [h,List.replicate_succ,block]
  rw [eq,List.take_append,List.length_replicate,List.take_replicate,List.take_replicate,segment]
  rw [show min (k-i.val) (d-i.val) = k-min k i.val by omega]

def level (k : ℕ) : Finset Node := (Finset.range (k+1)).image (segment k)

theorem level_length {k : ℕ} {w : Node} (h : w ∈ level k) : w.length=k := by
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp h
  have := Finset.mem_range.mp hr
  simp only [segment,List.length_append,List.length_replicate]
  omega

theorem level_card (k : ℕ) : (level k).card=k+1 := by
  unfold level
  rw [Finset.card_image_of_injective,Finset.card_range]
  intro a b h
  simpa [segment,List.count_append,List.count_replicate] using congrArg (List.count true) h

theorem levels (d : ℕ) : stems d = (Finset.range d).biUnion level := by
  ext w
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_biUnion.mpr ⟨k.val,Finset.mem_range.mpr k.isLt,
      Finset.mem_image.mpr ⟨min k.val i.val,Finset.mem_range.mpr (by omega),
        (take_block i _ k.isLt).symm⟩⟩
  · intro h
    obtain ⟨k,hk,hw⟩ := Finset.mem_biUnion.mp h
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hw
    have a := Finset.mem_range.mp hk
    have b := Finset.mem_range.mp hr
    let i : Fin d := ⟨r,by omega⟩
    refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image.mpr
      ⟨⟨k,a⟩,Finset.mem_univ _,?_⟩⟩
    exact (take_block i k a).trans (by simp only [i,min_eq_right (show r ≤ k by omega)])

theorem increment (d : ℕ) : 2*(stems d).card = d*(d+1) := by
  rw [levels,Finset.card_biUnion]
  · simp only [level_card]
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ,Nat.mul_add,ih]
      ring
  · intro i _ j _ hne
    exact Finset.disjoint_left.mpr (fun _ h g => hne ((level_length h).symm.trans (level_length g)))

theorem recurrence (d : ℕ) (ds : List ℕ) :
    (nodes (d::ds)).card = (stems d).card + d*(nodes ds).card := by
  rw [nodes,Finset.card_union_of_disjoint,Finset.card_biUnion]
  · simp [Finset.card_image_of_injective _ (List.append_right_injective _)]
  · intro i _ j _ hne
    apply Finset.disjoint_left.mpr
    rintro a ha hb
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨w,_,eq⟩ := Finset.mem_image.mp hb
    exact hne (block_injective (List.append_inj eq ((block_length j).trans (block_length i).symm)).1).symm
  · apply Finset.disjoint_left.mpr
    intro w h g
    rw [levels] at h
    obtain ⟨k,hk,hw⟩ := Finset.mem_biUnion.mp h
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp g
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hi
    have := level_length hw
    rw [List.length_append,block_length] at this
    have := Finset.mem_range.mp hk
    omega

theorem unit_width (f : ℕ) : Fintype.card (Vertex (widths 1 f)) = f+1 := by
  rw [Fintype.card_coe,Comb.count]
  have h := increment 1
  induction f with
  | zero => simp [widths,nodes]
  | succ f ih =>
    rw [widths,one_pow,recurrence,ih,one_mul]
    omega

theorem base_two : Fintype.card (Vertex [2]) = 5 ∧
    Fintype.card (Vertex [2]) ≠ 2*1*2^2 := by
  have h := increment 2
  rw [Fintype.card_coe,Comb.count,recurrence]
  simp only [nodes,Finset.card_singleton]
  omega
#print axioms recurrence
#print axioms increment
#print axioms unit_width
#print axioms base_two
end IndependentObservation
