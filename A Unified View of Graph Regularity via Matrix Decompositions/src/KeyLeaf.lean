import KeyNode
namespace GraphRegularity.Gate.Key.Leaf
open Machine
inductive State where
  | make (t : Join.Leaf.State)
  | copy (t : Copy.State (Option Bool))
  | skip (l d : Rows)
  | join (t : Write.State)
  | done (d : Rows)
deriving Repr
def step : State → Option State
  | .make t =>
    match Join.Leaf.step t with
    | some u => some (.make u)
    | none => match t with
      | .done d => some (.copy (.flip d [] []))
      | _ => none
  | .copy t =>
    match Copy.step t with
    | some u => some (.copy u)
    | none => match t with
      | .done l d => some (.skip l d)
      | _ => none
  | .skip (some _::l) d => some (.skip l d)
  | .skip (none::l) d => some (.join (.take l d []))
  | .join t =>
    match Write.step false t with
    | some u => some (.join u)
    | none => match t with
      | .done [] d => some (.done d)
      | _ => none
  | _ => none
theorem skipT (x : Tape) (l d : Rows) :
    Trace step (x.length+1) (.skip (row x ++ l) d) (.join (.take l d [])) := by
  induction x with
  | nil => exact .cons rfl (.refl _)
  | cons _ _ ih => exact .cons rfl ih

def time (n : ℕ) := 3*n+3+(Copy.time (2*(n+1))+(n+1+(Write.time n+1)+1)+1)
variable {n r : ℕ} (C : Fin r → Cut (Fin n)) (w : DistQ n) (D : ℕ)
theorem base (v : Fin n) :
    Within Join.Leaf.step (3*n+3) (.make n v.val false [] 0)
      (.done (Pool.saved (vs n) [∅,{v}])) := by
  let l := vs n
  have hv : v.val < l.length := by simp [l,vs]
  have eq : l[v.val] = v := by simp [l,vs]
  let x := l.take v.val
  let y := l.drop (v.val+1)
  have z : x ++ v::y = l := by
    unfold x y
    have a := List.getElem_cons_drop hv
    rw [eq] at a
    rw [a,List.take_append_drop]
  have h : (x ++ v::y).Nodup := by rw [z]; exact List.nodup_finRange _
  have u : v ∉ x := fun a => (List.nodup_append.mp h).2.2 v a v (by simp) rfl
  have t := Join.Leaf.leaf v x y u (List.nodup_cons.mp (List.nodup_append.mp h).2.1).1
  dsimp only at t
  rw [z,show x.length = v.val from List.length_take_of_le hv.le,
    show l.length = n by simp [l,vs]] at t
  exact .fromRun t

theorem construct (v : Fin n) :
    Within step (time n) (.make (.make n v.val false [] 0)) (.done (frame C w D (.leaf v))) := by
  let d := Pool.saved (vs n) [∅,{v}]
  let x := mask (vs n) ∅
  let y := mask (vs n) {v}
  have hx : x.length = n := by simp [x,mask,vs]
  have hy : y.length = n := by simp [y,mask,vs]
  have p := (base v).lift (g := step) State.make (by intro i j h; simp only [step,h])
  have q := (Copy.clone d).lift (g := step) State.copy (by intro i j h; simp only [step,h])
  have s := skipT x (row y ++ []) d
  have a := (Write.candidate false y [] d).lift (g := step) State.join
    (by intro i j h; simp only [step,h])
  rw [show d.length = 2*(n+1) by simp [d,Pool.savedSize,vs]] at q
  rw [hx] at s
  rw [hy] at a
  exact p.trans (.cons rfl ((Within.exactT q).trans (.cons rfl
    ((Within.exactT s).trans ((Within.exactT a).trans (.one rfl))))))
end GraphRegularity.Gate.Key.Leaf
