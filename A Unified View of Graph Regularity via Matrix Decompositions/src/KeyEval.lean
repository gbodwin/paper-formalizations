import KeyParse
namespace GraphRegularity.Gate.Key.Post
open Machine Pile
variable {n r b D : ℕ} {w : DistQ n} (C : Fin r → Cut (Fin n))
def forkTime (n r b D : ℕ) :=
  let k := capacity n D r
  k+1+1+((k+1+1)+(nodeTime n r b D + (k+1+1+1)+1))
def cost (n r b D : ℕ) := leafTime n D r + forkTime n r b D
def atPC (w : DistQ n) (b D : ℕ) (p : Prog) (s : Stack) :=
  State.next (bank n r) (mem b w D) (fields C) p s
variable [NeZero n] (h : Input b D w)
include h
theorem fork (x y : Dynamic.Tree (Fin n)) (p : Prog) (s : Stack) :
    Within step (forkTime n r b D)
      (atPC C w b D (.fork::p) (pack (frame C w D y) (pack (frame C w D x) s)))
      (atPC C w b D p (pack (frame C w D (.fork x y)) s)) := by
  let a := bank n r
  let m := mem b w D
  let g := fields C
  have l := (Within.exactT (takeT (frame C w D y) (pack (frame C w D x) s))).lift
    (g := step) (.right a m g p) (by intro i j e; simp only [step,e])
  have u := (Within.exactT (takeT (frame C w D x) s)).lift (g := step)
    (.left a m g p (frame C w D y)) (by intro i j e; simp only [step,e])
  have t := (combine C h x y).lift (g := step) (.join p s)
    (by intro i j e; simp only [step,e])
  exact (Within.cons (f := step) (x := atPC C w b D (.fork::p) (pack (frame C w D y) (pack (frame C w D x) s))) rfl (l.mono (Nat.succ_le_succ (space C w D y)))).trans
    ((Within.cons (f := step) (x := .right a m g p (.down (pack (frame C w D x) s) (frame C w D y))) rfl (u.mono (Nat.succ_le_succ (space C w D x)))).trans
      (.cons rfl (t.trans (.cons rfl (save a m g p s C w D _)))))

theorem evaluate (t : Dynamic.Tree (Fin n)) (p : Prog) (s : Stack) :
    Within step (nodes t * cost n r b D)
      (atPC C w b D (code t ++ p) s) (atPC C w b D p (pack (frame C w D t) s)) := by
  induction t generalizing p s with
  | leaf v =>
    rw [nodes,one_mul]
    exact (leaf _ _ _ p s C w D v).mono (Nat.le_add_right _ _)
  | fork x y ix iy =>
    rw [nodes,Nat.succ_mul,Nat.add_mul,code,List.append_assoc,List.append_assoc]
    exact ((ix (code y ++ .fork::p) _).trans (iy (.fork::p) _)).trans
      ((fork C h x y p s).mono (Nat.le_add_left _ _))
end GraphRegularity.Gate.Key.Post
