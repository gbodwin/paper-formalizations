import AxisFind
import AxisMap
namespace GraphRegularity.Gate.Axis.Scan
open Machine Addr
variable {n b : ℕ} {M : MatrixQ n} {u : DistQ n} {x : VecQ n}
def allowance (n b L : ℕ) :=
  let w := precision n b
  foundTime n b + eraseTime n w L + endTime n w L
def destination (w : ℕ) (M : MatrixQ n) (u : DistQ n) (x : VecQ n) (l : Queue) :
    Option (VecQ n) → State
  | none => .again (base w M u) l
  | some y => .hit (base w M u) (vector w (project M u x y true))
theorem search (hm : WL.Sized b M) (hu : WL.Sized b u) (hx : WL.Sized b x)
    (l : List (VecQ n)) (hl : ∀ y ∈ l, WL.Sized b y) (a : Queue) :
    let w := precision n b
    Within (step true) (l.length*missTime n b+allowance n b (cache n w l.length a))
      (.next (base w M u) (vector w x) (Rows.rows w l) a)
      (destination w M u x (a.reverse ++ Rows.rows w l) (Machine.probe M u x l).1) := by
  intro w
  induction l generalizing a with
  | nil =>
    simp only [List.length_nil,zero_mul,zero_add,cache,Rows.rows,
      List.flatMap_nil,List.append_nil,Machine.probe,destination]
    exact (Within.exactT (finish true _ a w x)).mono (Nat.le_add_left _ _)
  | cons y l ih =>
    let d : Data n := ⟨M,u,x,y⟩
    have hd : Sized b d := ⟨hm,hu,hx,hl y (by simp)⟩
    rw [Machine.probe,List.length_cons]
    split
    · rename_i h
      have z := found hd (Rows.rows w l) a h
      dsimp only at z
      rw [Rows.length] at z
      apply z.mono
      refine le_trans ?_ (Nat.le_add_left _ _)
      unfold allowance
      refine le_trans ?_ (Nat.le_add_right _ _)
      unfold eraseTime cache
      gcongr
      exact Nat.le_succ _
    · rename_i h
      have g := ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))
        ((Rows.encode (vector w y)).reverse ++ a)
      rw [room,List.reverse_append,List.reverse_reverse,List.append_assoc] at g
      rw [Nat.succ_mul,Nat.add_comm (l.length * _),Nat.add_assoc]
      exact (miss hd _ _ h).trans g
end GraphRegularity.Gate.Axis.Scan
