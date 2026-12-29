import AddrControl
namespace GraphRegularity.Gate.Addr
open Machine
variable (r : Bank) (e : Env) (s : Program.Code)
def readTime (w i : ℕ) := readCost w i + (w+(w+1+1)+1+1) + 1

theorem loadT {w i : ℕ} {l : List ℚ} (hp : r .ptr = 0) (hm : e.mem = table w l)
    (hi : i < l.length) :
    Runs .load (readTime w i) (put r .ptr i) e s r e (Program.code w (.lit l[i]) ++ s) := by
  intro c
  have a := (indexed w l i hi).lift (g := step) (.read c r e.grid e.out s)
    (by intro j k h; simp only [step,h])
  rw [← hm] at a
  have b := (output l[i] w s).lift (g := step) (.write c r e)
    (by intro j k h; simp only [step,h])
  have z : put r .ptr 0 = r := by rw [← hp]; exact Function.update_eq_self _ _
  exact .exactT (.cons (by simp [step,put,show Function.update r Reg.ptr 0 = r from z])
    (a.trans (.cons rfl (b.trans (.cons rfl (.refl _))))))

theorem branchT {l t : Grid} {b : Bool} (hp : r .ptr = 0) (hg : e.grid = l ++ some b::t)
    (u v : Cmd) {k : ℕ} {s' : Program.Code} (h : Runs (if b then u else v) k r e s r e s') :
    Runs (.branch u v) (l.length+1+(l.length+1)+(k+1)+1) (put r .ptr l.length) e s r e s' := by
  intro c
  have a := (probe l t b).lift (g := step) (.choose c r e.mem e.out s u v)
    (by intro j m h; simp only [step,h])
  rw [← hg] at a
  have z : put r .ptr 0 = r := by rw [← hp]; exact Function.update_eq_self _ _
  exact .cons (by simp [step,put,show Function.update r Reg.ptr 0 = r from z])
    ((Within.exactT a).trans (.cons rfl (h c)))

def store (e : Env) (a : Store) : Env := { e with out := a ++ e.out }
theorem revT (c : PC) (a b : Store) :
    Trace step (a.length+1) (.rev c r e a b) (.push c r e (a.reverse ++ b)) := by
  induction a generalizing b with
  | nil => exact .cons rfl (.refl _)
  | cons _ _ ih =>
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _)
theorem pushT (c : PC) (a : Store) :
    Trace step (a.length+1) (.push c r e a) (.go c r (store e a.reverse) []) := by
  induction a generalizing e with
  | nil => exact .cons rfl (.refl _)
  | cons _ _ ih =>
    simp only [store,List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _)
def saveTime (w k : ℕ) := Program.bill w k + 1 + ((w+1+1+(w+1+1))+1)+1
theorem saveT {k b : ℕ} {x : Expr} (hx : Expr.Small b x) (hk : x.ops ≤ k) :
    let w := Expr.width k b + 1
    Runs .save (saveTime w k) r e (Program.code w x) r (store e (record w x.value)) [] := by
  intro w c
  have a := (Within.fromRun (Program.machine hx hk)).lift (g := step) (.run c r e)
    (by intro j m h; simp only [step,h])
  have y := revT r e c (record w x.value) []
  have z := pushT r e c (record w x.value).reverse
  have len : (record w x.value).length = w+1 := by simp [record]
  rw [len,List.append_nil] at y
  rw [List.length_reverse,len,List.reverse_reverse] at z
  exact .cons rfl (a.trans (.cons rfl (.exactT (y.trans z))))
end GraphRegularity.Gate.Addr
