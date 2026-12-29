import Cells
/-! A graph with few distinct rows has a short exact cut representation. -/
namespace Balanced
open Certified Notes Sketch Finset
variable {n : ℕ}

def neighbors (E : EdgeList n) (x : V n) := univ.filter fun y => edge E x y
def keys (E : EdgeList n) := univ.image (neighbors E)
def fiber (E : EdgeList n) (T : Finset (V n)) :=
  univ.filter fun x => neighbors E x = T
def twins (E : EdgeList n) : Parts (V n) := (keys E).image (fiber E)

theorem key_mem (E : EdgeList n) (x : V n) : neighbors E x ∈ keys E :=
  mem_image_of_mem _ (mem_univ _)

theorem fiber_eq (E : EdgeList n) (x : V n) (T : Finset (V n)) :
    x ∈ fiber E T ↔ neighbors E x = T := by simp [fiber]

theorem twins_partition (E : EdgeList n) : Partition (twins E) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro U hu W hw ne
    obtain ⟨T,_,rfl⟩ := mem_image.mp hu
    obtain ⟨S,_,rfl⟩ := mem_image.mp hw
    exact disjoint_left.mpr fun x hx hy => ne (congrArg (fiber E)
      (((fiber_eq E x T).mp hx).symm.trans ((fiber_eq E x S).mp hy)))
  · intro U hu
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hu
    obtain ⟨x,_,rfl⟩ := mem_image.mp ht
    exact ⟨x,(fiber_eq _ _ _).mpr rfl⟩
  · intro x
    exact ⟨_,mem_image_of_mem (fiber E) (key_mem E x),(fiber_eq _ _ _).mpr rfl⟩

theorem exact_cut (E : EdgeList n) : Cut (keys E).card (embed (matrix E)) := by
  have h : embed (matrix E) = ∑ T ∈ keys E, box (fiber E T) T := by
    ext x y
    rw [Matrix.sum_apply,sum_eq_single_of_mem _ (key_mem E x)]
    · have hx : x ∈ fiber E (neighbors E x) := (fiber_eq _ _ _).mpr rfl
      have hy : y ∈ neighbors E x ↔ edge E x y := by simp [neighbors]
      simp [embed,matrix,box,hx,hy,apply_ite Rat.cast]
    · intro S _ hs
      simp [box,fiber,Ne.symm hs]
  rw [h]
  exact cost_sum _ _ _ fun T _ => by simpa using cut_one (fiber E T) T 1

theorem row_eq (E : EdgeList n) {U : Finset (V n)} (hu : U ∈ twins E)
    {x a : V n} (hx : x ∈ U) (ha : a ∈ U) (y : V n) : edge E x y = edge E a y := by
  obtain ⟨T,_,rfl⟩ := mem_image.mp hu
  have he := ((fiber_eq _ _ _).mp hx).trans ((fiber_eq _ _ _).mp ha).symm
  have H : y ∈ neighbors E x ↔ y ∈ neighbors E a := by rw [he]
  simpa [neighbors] using H

theorem symmetric (E : EdgeList n) (x y : V n) : edge E x y = edge E y x := by
  simp [edge,ne_comm,or_comm]

theorem exact_blocks (E : EdgeList n) :
    OnBlocks (embed (matrix E)) (twins E) (fun p => (coeff (matrix E) p:ℝ)) := by
  intro U hu W hw x hx y hy
  have hn : U.Nonempty ∧ W.Nonempty := ⟨⟨x,hx⟩,⟨y,hy⟩⟩
  have he : edge E x y = edge E (U.min' hn.1) (W.min' hn.2) := by
    rw [row_eq E hu hx (min'_mem U hn.1),symmetric E _ y,
        row_eq E hw hy (min'_mem W hn.2),symmetric]
  simp only [coeff,dite_eq_left hn,embed,matrix,Matrix.of_apply,he]
end Balanced
