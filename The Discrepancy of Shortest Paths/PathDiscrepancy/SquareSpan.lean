import PathDiscrepancy.SquareRows
import Mathlib.Data.Finset.Max

namespace PathDiscrepancy.Square
open Finset
variable {N : ℕ} {l : Tag}

theorem span (a : 0 < l.1.1) (cop : Nat.Coprime l.1.1 l.1.2)
    (ne : (row N l).Nonempty) :
    max l.1.1 l.1.2 * ((row N l).card - 1) < N ∧
    ∃ p, row N l = (range (row N l).card).image (atStep N l p) := by
  obtain ⟨p,hp,lo⟩ := exists_min_image (row N l) Prod.fst ne
  obtain ⟨q,hq,hi⟩ := exists_max_image (row N l) Prod.fst ne
  obtain ⟨k,x,y⟩ := progress a cop hp hq (lo q hq)
  have ends := coords.mp (in_row.mp hq).1
  have top := (flip_ok l.2.1 ends.2).1
  have mx : p.1 + l.1.1*k < N := x ▸ ends.1
  have my : flip N l.2.1 p.2 + l.1.2*k < N := y ▸ top
  have image : row N l = (range (k+1)).image (atStep N l p) := by
    ext u
    constructor
    · intro hu
      obtain ⟨j,i,f⟩ := progress a cop hp hu (lo u hu)
      have b := hi u hu
      rw [x,i] at b
      have le := Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left b) a
      refine mem_image.mpr ⟨j,mem_range.mpr (by omega),Prod.ext i.symm ?_⟩
      change flip N l.2.1 (flip N l.2.1 p.2 + l.1.2*j) = u.2
      rw [← f,(flip_ok l.2.1 (coords.mp (in_row.mp hu).1).2).2]
    intro m
    obtain ⟨j,hj,rfl⟩ := mem_image.mp m
    have le := Nat.le_of_lt_succ (mem_range.mp hj)
    exact fill hp j ((Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _).trans_lt mx)
      ((Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _).trans_lt my)
  have inj : Function.Injective (atStep N l p) := by
    intro i j h
    exact Nat.eq_of_mul_eq_mul_left a (Nat.add_left_cancel (congrArg Prod.fst h))
  have card : (row N l).card = k+1 := by rw [image,card_image_of_injective _ inj,card_range]
  rw [card,Nat.add_sub_cancel]
  refine ⟨?_,p,image⟩
  rcases le_total l.1.1 l.1.2 with b|b
  · rw [max_eq_right b]; omega
  rw [max_eq_left b]; omega

end PathDiscrepancy.Square
