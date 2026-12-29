import AxisPieces
namespace GraphRegularity.Gate.Axis.Scan
open Machine Addr
variable {n b : ℕ} {d : Data n} {M : MatrixQ n} {u : DistQ n} {x : VecQ n}

def mapTime (n b : ℕ) :=
  let w := precision n b
  popTime n w+(workTime n b false+1)+(size n w+1+1)+pushTime n w
theorem one (hd : Sized b d) (l a : Queue) :
    let w := precision n b
    let e := base w d.M d.u
    let p := vector w d.x
    let v := vector w (project d.M d.u d.x d.y false)
    Within (step false) (mapTime n b)
      (.next e p (Rows.encode (vector w d.y) ++ l) a)
      (.next e p l ((Rows.encode v).reverse ++ a)) := by
  intro w e p v
  have s := discardT false e p (vector w d.y) v l a
  rw [lengthV] at s
  exact (((Within.exactT (pop false e p l a w d.y)).trans (.cons rfl (act hd l a false))).trans
    (.cons rfl (.exactT s))).trans (.exactT (push false e p l a w _))

def cache (n w k : ℕ) (a : Queue) := k*Rows.slot n w+a.length
theorem room (w : ℕ) (y : VecQ n) (k : ℕ) (a : Queue) :
    cache n w k ((Rows.encode (vector w y)).reverse ++ a) = cache n w (k+1) a := by
  simp [cache,Rows.slot,Rows.encode,lengthV,size,Nat.succ_mul,add_assoc]; omega

theorem sweep (hm : WL.Sized b M) (hu : WL.Sized b u) (hx : WL.Sized b x)
    (l : List (VecQ n)) (hl : ∀ y ∈ l, WL.Sized b y) (a : Queue) :
    let w := precision n b
    let e := base w M u
    let v := l.map fun y => project M u x y false
    Within (step false) (l.length*mapTime n b+endTime n w (cache n w l.length a))
      (.next e (vector w x) (Rows.rows w l) a)
      (.again e (a.reverse ++ Rows.rows w v)) := by
  intro w e
  induction l generalizing a with
  | nil =>
    simp only [List.length_nil,zero_mul,zero_add,cache,List.map_nil,Rows.rows,
      List.flatMap_nil,List.append_nil]
    exact .exactT (finish false e a w x)
  | cons y l ih =>
    let d : Data n := ⟨M,u,x,y⟩
    let v := project M u x y false
    have hd : Sized b d := ⟨hm,hu,hx,hl y (by simp)⟩
    have g := ih (fun j h => hl j (List.mem_cons_of_mem _ h))
      ((Rows.encode (vector w v)).reverse ++ a)
    dsimp only at g ⊢
    rw [room,List.reverse_append,List.reverse_reverse,List.append_assoc] at g
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm (l.length * _),Nat.add_assoc]
    exact (one hd _ _).trans g
end GraphRegularity.Gate.Axis.Scan
