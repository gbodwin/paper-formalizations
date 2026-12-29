prelude
import Cells
namespace PairLaw
open LocalGraph JointCover Rounding Fabric
variable {A : Type} [DecidableEq A] {n N P Q T : Nat}

def cell (P i : Nat) : Seed := (decide (i < P),decide (i=P))

theorem prefix_mass (h : P < Q) (w : Seed → Nat) :
    mass (List.range Q) (fun i => w (cell P i)) = mass (cells P Q) w := by
  induction Q with
  | zero => omega
  | succ Q ih =>
    rw [List.range_succ,append,mcons,mnil,Nat.add_zero]
    by_cases he : P=Q
    · subst Q
      rw [Host.list_congr (g := fun _ => w (true,false)) (fun i hi => by
        have := List.mem_range.mp hi
        simp [cell,this,Nat.ne_of_lt this]),mconst,List.length_range]
      simp [cell,cells,append,rep]
    · rw [ih (by omega)]
      have hh : P < Q := by omega
      simp only [cells,append,rep,cell,Nat.not_lt_of_ge (Nat.le_of_lt hh),Ne.symm he,
        decide_false,show Q+1-P-1=Q-P-1+1 by omega,Nat.add_mul,Nat.one_mul]
      omega

theorem prefix_draw (h : P < Q) (xs : List A) (w : (A → Seed) → Nat) :
    mass (draw (P+1) (List.range Q) xs) (fun f => w (fun x => cell P (f x))) =
      mass (draw (false,false) (cells P Q) xs) w := by
  induction xs generalizing w with
  | nil =>
    simp [draw,cell,show ¬P+1<P by omega]
  | cons a xs ih =>
    rw [draw,draw,mjoin,mjoin]
    simp only [mapMass]
    have he (i : Nat) (f : A → Nat) :
        (fun y => cell P (if y = a then i else f y)) =
        (fun y => if y = a then cell P i else cell P (f y)) := by funext y;split <;> rfl
    simp only [he]
    let F := fun i (f : A → Seed) => w (fun y => if y=a then i else f y)
    have hh (i : Nat) := ih (F (cell P i))
    unfold F at hh
    simp only [hh]
    exact prefix_mass h (fun i => mass (draw (false,false) (cells P Q) xs) (F i))
end PairLaw
