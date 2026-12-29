prelude
import Stub37
namespace Twin

structure Rate where
  num : Nat
  den : Nat
deriving Repr, DecidableEq

variable {I : Type}
@[reducible]
def fits (cap use : I → Nat) (r : Rate) (i : I) :=
  r.num * use i ≤ cap i * r.den

/-- Fold over positive loads. No fraction is compared by division or floating point. -/
def best (cap use : I → Nat) : List I → Rate
  | [] => ⟨0,1⟩
  | i::is =>
    let r := best cap use is
    if use i = 0 then r else
    if is.any (fun j => decide (0 < use j)) ∧ fits cap use r i then r
    else ⟨cap i,use i⟩

variable {l : List I} {C U : I → Nat}
structure Opt (C U : I → Nat) (l : List I) (r : Rate) : Prop where
  den : 0 < r.den
  feasible : ∀ i ∈ l, fits C U r i
  attained : (∃ i ∈ l, 0 < U i) → ∃ i ∈ l, r = ⟨C i,U i⟩

theorem smaller {r : Rate} {i j : I} (hd : 0 < r.den)
    (h : C i * r.den ≤ r.num * U i) (hj : fits C U r j) :
    fits C U ⟨C i,U i⟩ j := by
  apply Nat.le_of_mul_le_mul_right _ hd
  change C i * U j * r.den ≤ C j * U i * r.den
  calc
    _ = C i * r.den * U j := by ac_rfl
    _ ≤ r.num * U i * U j := Nat.mul_le_mul_right _ h
    _ = r.num * U j * U i := by ac_rfl
    _ ≤ C j * r.den * U i := Nat.mul_le_mul_right _ hj
    _ = _ := by ac_rfl

theorem maxRate (C U : I → Nat) (l : List I) : Opt C U l (best C U l) := by
  induction l with
  | nil => exact ⟨Nat.zero_lt_succ _,by simp,by simp⟩
  | cons i l ih =>
    let r := best C U l
    have extend (h : fits C U r i)
        (hk : (∃ j ∈ i::l, 0 < U j) → ∃ j ∈ l, 0 < U j) :
        Opt C U (i::l) r := by
      refine ⟨ih.den,?_,?_⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl|h'
        · exact h
        · exact ih.feasible _ h'
      · intro hx
        obtain ⟨j,hj,he⟩ := ih.attained (hk hx)
        exact ⟨j,List.mem_cons_of_mem _ hj,he⟩
    rw [best]
    by_cases hz : U i = 0
    · simp only [hz,ite_true]
      apply extend (by simp [fits,hz])
      rintro ⟨j,hj,hp⟩
      rcases List.mem_cons.mp hj with rfl|hj
      · omega
      · exact ⟨_,hj,hp⟩
    · simp only [hz,ite_false]
      split
      next hg =>
        apply extend hg.2
        simpa using fun _ : (∃ j ∈ i::l, 0 < U j) => hg.1
      next hg =>
        refine ⟨Nat.pos_of_ne_zero hz,?_,fun _ => ⟨i,List.mem_cons_self,rfl⟩⟩
        intro j hj
        rcases List.mem_cons.mp hj with rfl|hj
        · exact Nat.le_refl _
        by_cases hp : U j = 0
        · simp [fits,hp]
        have hpos : l.any (fun j => decide (0 < U j)) := by
          exact List.any_eq_true.mpr ⟨j,hj,by simp [Nat.pos_of_ne_zero hp]⟩
        have bad : ¬ fits C U r i := fun h => hg ⟨hpos,h⟩
        exact smaller ih.den (Nat.le_of_not_ge bad) (ih.feasible j hj)

/-- The output dominates any rational feasible scale. -/
theorem optimal {r s : Rate} (h : Opt C U l r) (live : ∃ i ∈ l, 0 < U i)
    (fit : ∀ i ∈ l, fits C U s i) : s.num * r.den ≤ r.num * s.den := by
  obtain ⟨i,hi,rfl⟩ := h.attained live
  exact fit i hi

/-- Cross-multiplied lower bounds require no representation of the solver's
internal multiplier. They follow at every arc from any feasible scalar. -/
theorem reaches {r : Rate} (h : Opt C U l r) (live : ∃ i ∈ l, 0 < U i)
    {target reward : Nat} (lo : ∀ i ∈ l, target * U i ≤ reward * C i) :
    target * r.den ≤ reward * r.num := by
  obtain ⟨i,hi,rfl⟩ := h.attained live
  exact lo i hi
end Twin
