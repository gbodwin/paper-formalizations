import Repair.Reach
namespace Directed.Difference
open Finset Program
variable {V : Type} [LinearOrder V] [Fintype V] {c : V → V → ℚ} {d : V → ℚ}
    {D : Arcs V} {a b : V}

def cross (c : V → V → ℚ) (d : V → ℚ) (S : Finset V) :=
  (S ×ˢ (univ \ S)).image (fun e => d e.1 + c e.1 e.2 - d e.2)

def delta (c : V → V → ℚ) (d : V → ℚ) (S : Finset V) :=
  let X := cross c d S
  if h : X.Nonempty then X.min' h else 0

def shift (c : V → V → ℚ) (d : V → ℚ) (S : Finset V) :=
  let v := delta c d S
  (cache (univ.sort (· ≤ ·)) (fun i => if i ∈ S then d i else d i + v)).read

theorem shifted (fit : Fits c d) (tight : Tight c d D) (no : b ∉ reach c d D a) :
    let S := reach c d D a
    let y := shift c d S
    Fits c y ∧ Tight c y D ∧ S ⊂ reach c y D a := by
  let S := reach c d D a
  let X := cross c d S
  let v := delta c d S
  let y := shift c d S
  have aa : a ∈ S := reached.mpr (.refl _)
  have member (i j : V) (h : i ∈ S) (k : j ∉ S) : d i+c i j-d j ∈ X :=
    mem_image.mpr ⟨(i,j),mem_product.mpr ⟨h,mem_sdiff.mpr ⟨mem_univ _,k⟩⟩,rfl⟩
  have ne : X.Nonempty := ⟨_,member a b aa no⟩
  have eq : v = X.min' ne := dite_eq_left ne
  have z := min'_mem X ne
  rw [← eq] at z
  obtain ⟨⟨i,j⟩,e,r⟩ := mem_image.mp z
  obtain ⟨is,js⟩ := mem_product.mp e
  have jn : j ∉ S := (mem_sdiff.mp js).2
  change d i + c i j - d j = v at r
  have np : 0 ≤ v := by linarith [fit i j]
  have keep (x) (m : x ∈ S) : y x = d x := by simp [y,shift,cache_eq,m]
  have inc (x) (m : x ∉ S) : y x = d x + v := by simp [y,shift,cache_eq,m,v]
  have next : S ⊆ reach c y D a := by
    apply carry
    intro x h w p
    have m := extend h p
    unfold link at *
    rw [keep x h,keep w m]
    exact p
  have nj : j ∈ reach c y D a := by
    apply extend (next is)
    left
    rw [inc j jn,keep i is]
    linarith
  refine ⟨?_,?_,next,fun h => jn (h nj)⟩
  · intro x w
    change y w ≤ y x + c x w
    by_cases hx : x ∈ S
    · rw [keep x hx]
      by_cases hw : w ∈ S
      · rw [keep w hw]; exact fit x w
      rw [inc w hw]
      have m := min'_le X _ (member x w hx hw)
      rw [← eq] at m
      linarith
    rw [inc x hx]
    by_cases hw : w ∈ S
    · rw [keep w hw]; linarith [fit x w]
    rw [inc w hw]; linarith [fit x w]
  intro x w e
  change y w = y x + c x w
  have e1 := tight x w e
  by_cases hx : x ∈ S
  · rw [keep x hx,keep w (extend hx (.inl e1))]
    exact e1
  have hw : w ∉ S := fun m => hx (extend m (.inr e))
  rw [inc x hx,inc w hw]; linarith

def grow (c : V → V → ℚ) (D : Arcs V) (a b : V) : ℕ → (V → ℚ) → (V → ℚ)
  | 0,d => d
  | k+1,d =>
    let S := reach c d D a
    if b ∈ S then d else grow c D a b k (shift c d S)

theorem grown (fit : Fits c d) (tight : Tight c d D) (k : ℕ)
    (fuel : Fintype.card V ≤ k+(reach c d D a).card) :
    let y := grow c D a b k d
    Fits c y ∧ Tight c y D ∧ b ∈ reach c y D a := by
  induction k generalizing d with
  | zero =>
    have full := eq_univ_of_card (reach c d D a) (le_antisymm (card_le_univ _) (by simpa using fuel))
    exact ⟨fit,tight,by simp [grow,full]⟩
  | succ k ih =>
    simp only [grow]
    split
    next h => exact ⟨fit,tight,h⟩
    next h =>
      obtain ⟨x,y,z⟩ := shifted fit tight h
      exact ih x y (by have := card_lt_card z; omega)
end Directed.Difference
