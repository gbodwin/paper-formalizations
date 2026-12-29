import Repair.Solver
namespace Directed.Difference
open Finset
def Whole (L : ℕ) (x : ℚ) := ∃ j : ℤ, x*L = (j:ℚ)
variable {L n : ℕ} {x y : ℚ}

theorem Whole.zero : Whole L 0 := ⟨0,by simp⟩
theorem Whole.one : Whole L 1 := ⟨L,by simp⟩
theorem Whole.add (h : Whole L x) (k : Whole L y) : Whole L (x+y) := by
  obtain ⟨i,q⟩ := h
  obtain ⟨j,r⟩ := k
  exact ⟨i+j,by rw [add_mul,q,r,Int.cast_add]⟩
theorem Whole.sub (h : Whole L x) (k : Whole L y) : Whole L (x-y) := by
  obtain ⟨i,q⟩ := h
  obtain ⟨j,r⟩ := k
  exact ⟨i-j,by rw [sub_mul,q,r,Int.cast_sub]⟩
theorem Whole.four (h : Whole L x) : Whole L (4*x) := by
  rw [show 4*x=x+x+(x+x) by ring]
  exact (h.add h).add (h.add h)
theorem Whole.sum {I : Type} (S : Finset I) {u : I → ℚ} (h : ∀ i ∈ S, Whole L (u i)) :
    Whole L (∑ i ∈ S, u i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [sum_empty]; exact Whole.zero
  | @insert i S m ih =>
    rw [sum_insert m]
    exact (h i (mem_insert_self ..)).add (ih (fun j q => h j (mem_insert_of_mem q)))

theorem Whole.den (h : Whole L x) (hl : 0 < L) : x.den ≤ L := by
  obtain ⟨i,e⟩ := h
  have eq : x = Rat.divInt i L := by
    rw [Rat.divInt_eq_div,Int.cast_natCast,eq_div_iff (by positivity)]
    exact e
  rw [eq]
  exact_mod_cast Int.le_of_dvd (by positivity : (0:ℤ) < L) (Rat.den_dvd i L)

variable {V : Type} [Fintype V] [LinearOrder V] {c : V → V → ℚ} {d : V → ℚ}
theorem shifts (f : ∀ i j, Whole L (c i j)) (u : ∀ i, Whole L (d i)) (S : Finset V) :
    ∀ i, Whole L (shift c d S i) := by
  have q : Whole L (delta c d S) := by
    unfold delta
    dsimp only
    split
    next ne =>
      obtain ⟨p,_,e⟩ := mem_image.mp (min'_mem _ ne)
      rw [← e]
      exact ((u p.1).add (f _ _)).sub (u p.2)
    exact Whole.zero
  intro i
  simp only [shift,Program.cache_eq]
  split
  · exact u i
  exact (u i).add q

theorem grows (f : ∀ i j, Whole L (c i j)) (u : ∀ i, Whole L (d i))
    (D : Arcs V) (a b : V) (k : ℕ) :
    ∀ i, Whole L (grow c D a b k d i) := by
  induction k generalizing d with
  | zero => exact u
  | succ k ih =>
    simp only [grow]
    split
    · exact u
    exact ih (shifts f u _)

theorem stays (f : ∀ i j, Whole L (c i j)) (u : ∀ i, Whole L (d i))
    (l : Arcs V) : ∀ i, Whole L ((optimize c d l).1 i) := by
  induction l with
  | nil => exact u
  | cons e l ih =>
    obtain ⟨a,b⟩ := e
    exact grows f ih (optimize c d l).2 a b (Fintype.card V)
end Directed.Difference
