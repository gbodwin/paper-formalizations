import PublicGoods.RationalDual
import PublicGoods.RationalPack
set_option autoImplicit false
namespace PublicGoods.Exact
open Economy
variable {n k : ℕ}

def nextIds (r : QV n) := (List.finRange n).filter (fun i => decide (0 < r i))

theorem next_eq (r : QV n) :
    (nextIds r).toFinset = positiveSet (liftQ r) := by
  ext i
  simp [nextIds,positiveSet,liftQ]

variable [NeZero n]
def floorQ (D : Data n k) (a : QV n) :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => payQ D a i - payQ D 0 i)

theorem floor_spec (D : Data n k) (a : QV n) :
    let t := pay D (liftQ a) - pay D 0
    (floorQ D a : ℝ) ∈ FloorLP t ∧ IsMaxOn id (FloorLP t) (floorQ D a : ℝ) := by
  have eq (i : Fin n) :
      ((payQ D a i - payQ D 0 i : ℚ) : ℝ) = (pay D (liftQ a) - pay D 0) i := by
    rw [Rat.cast_sub,cast_pay,cast_pay,Pi.sub_apply]
    have he : liftQ (0 : QV n) = 0 := by ext; simp [liftQ]
    rw [he]
  constructor
  · intro i
    rw [← eq,Rat.cast_le]
    exact Finset.inf'_le _ (Finset.mem_univ i)
  intro y hy
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i => payQ D a i - payQ D 0 i)
  rw [floorQ,hi,eq]
  exact hy i

theorem grand_spec (D : Data n k) (hd : Valid D) (a : QV n) (ha : feasibleQ a) :
    let u := Exact.gain D a (List.finRange n)
    let E := economy D hd
    E.Opt 1 (E.u (liftQ a)) (liftQ u.point) ∧
      E.gain (E.u (liftQ a)) (liftQ u.point) = u.value := by
  let u := Exact.gain D a (List.finRange n)
  let E := economy D hd
  obtain ⟨hx,_,_,hr,hub⟩ := gain_spec D a (List.finRange n)
  have hlo : (u.value : ℝ) ≤ E.gain (E.u (liftQ a)) (liftQ u.point) :=
    (Finset.le_inf'_iff _ _).mpr fun i _ =>
      le_sub_iff_add_le.mpr ((gain_iff _ _ _ _ _).mp hr i (List.mem_finRange i))
  have hhi (b : RV n) (hb : b ∈ Box) : E.gain (E.u (liftQ a)) b ≤ u.value := by
    refine hub b hb (fun i hi => False.elim (hi (List.mem_finRange i))) _ ?_ ?_
    · have h0 : 0 ≤ E.u (liftQ a) 0 := (E.range ((feasible_iff _).mp ha)).1 0
      exact (E.gain_le _ _ 0).trans ((sub_le_self _ h0).trans ((E.range hb).2 0))
    exact (gain_iff _ _ _ _ _).mpr fun i _ => le_sub_iff_add_le.mp (E.gain_le _ _ i)
  exact ⟨⟨hx,fun b hb => (hhi b hb).trans hlo⟩,le_antisymm (hhi _ hx) hlo⟩

end PublicGoods.Exact
