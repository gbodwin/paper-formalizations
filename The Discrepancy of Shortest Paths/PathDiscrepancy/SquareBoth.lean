import PathDiscrepancy.GridObstruction

namespace PathDiscrepancy.Square
open Finset PointLine
variable {t : ℕ} {P : Finset Tag} {p q : Site}

def throughBoth (N : ℕ) (P : Finset Tag) (p q : Site) :=
  P.filter fun i => p ∈ row N i ∧ q ∈ row N i

theorem load_eq (N : ℕ) (P : Finset Tag) (p q : Site) :
    gram P (bitMatrix (row N)) p q = (throughBoth N P p q).card := by
  rw [show (throughBoth N P p q).card = ∑ _i ∈ throughBoth N P p q, (1:ℕ) by simp]
  unfold gram throughBoth
  rw [sum_filter]
  exact sum_congr rfl fun i _ => by
    by_cases a : p ∈ row N i <;> by_cases b : q ∈ row N i <;> simp [bitMatrix,a,b]

theorem Example.regular (h : Example t P) :
    Regular P (sites (side t)) (row (side t)) (32*t^2) 512 := by
  refine ⟨h.equal.symm,by rw [h.count]; unfold side; exact le_of_eq (by ring),
    fun _ _ => filter_subset _ _,?_,?_,?_⟩
  · intro i m
    obtain ⟨a,b⟩ := h.lengths i m
    exact ⟨a,by omega⟩
  · intro x hx
    rw [load_eq]
    have e : throughBoth (side t) P x x = pencil (side t) P x := by simp [throughBoth,pencil]
    rw [e]
    exact (h.degrees x hx).2.trans (by omega)
  intro x hx y hy ne
  rw [load_eq]
  refine card_le_one.mpr ?_
  intro i hi j hj
  obtain ⟨mi,a,b⟩ := mem_filter.mp hi
  obtain ⟨mj,c,d⟩ := mem_filter.mp hj
  exact h.lines_injective mi mj (two_points (fun e => ne (h.points_injective e))
    ((h.incidence _ mi _ hx).mp a) ((h.incidence _ mi _ hy).mp b)
    ((h.incidence _ mj _ hx).mp c) ((h.incidence _ mj _ hy).mp d))

theorem contrast (ext : RMS.OrderedRanks.{0,0}) (n B : ℕ) :
    ∃ (t : ℕ) (P : Finset Tag), n ≤ P.card ∧ Example t P ∧
      (∃ c, B*(RMS.squares P (row (side t)) (sites (side t)) c)^3 < P.card^4) ∧
      ∃ Y ⊆ sites (side t), (∀ c, P.card^4 ≤ loss 512 * (RMS.squares P (row (side t)) Y c)^3) ∧
        ∀ b : Y → Bool, P.card^4 ≤ loss 512 *
          (RMS.squares P (restrict Y (row (side t))) univ b)^3 := by
  obtain ⟨t,P,b,h,small⟩ := obstruction (n+1) B
  exact ⟨t,P,by omega,h,small,h.regular.both (RMS.ordered_larsen ext)
    (by omega) (Nat.mul_pos (by decide) (Nat.pow_pos h.pos))⟩

end PathDiscrepancy.Square
