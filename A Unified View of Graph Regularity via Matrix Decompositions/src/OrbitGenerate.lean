import OrbitQueue
namespace GraphRegularity.Gate.Orbit
open Machine Addr Cost
variable {n : ℕ}
def suffix (w n : ℕ) (z : Bool) (k : ℕ) :=
  ((List.finRange n).drop k).flatMap fun i => Axis.Rows.encode (vector w (unitVec (z,i)))
theorem group (b : ℕ) (u : DistQ n) (z : Bool) (j : ℕ) (l : Queue) (k : ℕ) (hk : k ≤ n) :
    let w := precision n b
    let p := head w u
    let g := Pack.grid n
    Within step (k*per n w) (.next z n k j p g (suffix w n z k ++ l))
      (.next z n 0 j p g (suffix w n z 0 ++ l)) := by
  intro w p g
  induction k with
  | zero => rw [zero_mul]; exact .exactT (.refl _)
  | succ k ih =>
    have a := single z j (suffix w n z (k+1) ++ l) b u ⟨k,hk⟩
    have e : suffix w n z k ++ l = Axis.Rows.encode (vector w (unitVec (z,⟨k,hk⟩))) ++
        (suffix w n z (k+1) ++ l) := by
      have h : k < (List.finRange n).length := by simp;omega
      unfold suffix
      rw [← List.getElem_cons_drop h,List.flatMap_cons,List.append_assoc]
      simp
    have t := ih (by omega)
    rw [e] at t
    rw [Nat.succ_mul,add_comm]
    exact a.trans t
def start (n : ℕ) (p : Store) := State.grid p (.row n 0 0 [])
def queue (n w : ℕ) := Axis.Rows.rows w ((order n).map unitVec)
def time (n w : ℕ) :=
  let k := n*per n w
  n*(n+2)+1+(n+1+(k+(k+(n*(n+1)+1+1)+1))+1)
theorem generate (b : ℕ) (u : DistQ n) :
    let w := precision n b
    let p := head w u
    Within step (time n w) (start n p) (.done n p (queue n w)) := by
  intro w p
  have g := (Select.Diagonal.generate n).lift (g:=step) (.grid p)
    (by intro i j h;simp only [step,h])
  have s := splitT n 0 0 p (Pack.grid n) n
  rw [zero_add] at s
  have a := group b u false n [] n le_rfl
  have c := group b u true 0 (suffix w n false 0) n le_rfl
  have z (f : Bool) : suffix w n f n = [] := by simp [suffix,List.drop_eq_nil_of_le]
  dsimp only at a c
  rw [z,List.append_nil,List.append_nil] at a
  rw [z,List.nil_append] at c
  have h := wipeT n p (Pack.grid n) (queue n w)
  rw [Select.gridLen] at h
  rw [show queue n w = suffix w n true 0 ++ suffix w n false 0 by
    simp [queue,order,Axis.Rows.rows,suffix,List.flatMap_map]] at h ⊢
  exact g.trans (.cons rfl (s.trans (a.trans (.cons rfl (c.trans (.cons rfl h))))))
end GraphRegularity.Gate.Orbit
