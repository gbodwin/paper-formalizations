import AddrLoops
import AddrRecords
namespace GraphRegularity.Gate.Addr
open Machine
def Offset (r : Bank) (a : Cmd) (k i : ℕ) :=
  ∀ (e : Env) (s : Program.Code) (j : ℕ),
    Runs a k (put r .ptr j) e s (put r .ptr (j+i)) e s
variable {r : Bank} {a b : Cmd} {k l i j : ℕ}
theorem Offset.seq (u : Offset r a k i) (v : Offset r b l j) :
    Offset r (a ⋉ b) (k+l+1) (i+j) := by
  intro e s p
  rw [← add_assoc]
  exact (u e s p).seq (v e s _)
theorem bump (r : Bank) : Offset r .bump 1 1 := by
  intro e s j c
  exact .one (by simp [step,put])
theorem plus (r : Bank) (x : Reg) (h : x ≠ .ptr) :
    Offset r (.add x .ptr) (addCost (r x)) (r x) := by
  intro e s j
  simpa [put,h] using copyT (put r .ptr j) e s x .ptr h

def scale (x : Reg) := Cmd.add x .tmp ⋉ .loop .tmp (.add .size .ptr)
def scaleTime (n i : ℕ) := addCost i + loopTime i (addCost n) + 1
theorem scaled (r : Bank) (x : Reg) (h : x ≠ .ptr) (t : x ≠ .tmp) (ht : r .tmp = 0) :
    Offset r (scale x) (scaleTime (r .size) (r x)) (r x*r .size) := by
  intro e s j
  have u := copyT (put r .ptr j) e s x .tmp t
  simp only [put,Function.update_of_ne h,Function.update_of_ne (by decide : Reg.tmp ≠ .ptr),
    ht,zero_add] at u
  suffices v : ∀ k d : ℕ, Runs (.loop .tmp (.add .size .ptr)) (loopTime k (addCost (r .size)))
      (put (put r .ptr d) .tmp k) e s (put r .ptr (d+k*r .size)) e s from u.seq (v _ _)
  intro k
  induction k with
  | zero =>
    intro d c
    have z : put r .tmp 0 = r := by rw [← ht]; exact Function.update_eq_self _ _
    rw [zero_mul,add_zero,loopTime,zero_mul,zero_add]
    exact .one (by simp [step,put,show Function.update r Reg.tmp 0 = r from z,
      Function.update_comm (show Reg.ptr ≠ .tmp by decide)])
  | succ k ih =>
    intro d c
    have p := copyT (put (put r .ptr d) .tmp k) e s .size .ptr (by decide)
    have eq : put (put r .ptr d) .tmp k = put (put r .tmp k) .ptr d := update _ _ (by decide) _ _ _
    rw [eq] at p
    simp only [put,Function.update_self,Function.update_idem,
      Function.update_of_ne (by decide : Reg.size ≠ .ptr),
      Function.update_of_ne (by decide : Reg.size ≠ .tmp)] at p
    have m := ih (d+r .size)
    rw [update .ptr .tmp (by decide)] at m
    rw [show loopTime (k+1) (addCost (r .size)) =
      addCost (r .size) + loopTime k (addCost (r .size))+1 by unfold loopTime; ring,
      show d+(k+1)*r .size = d+r .size+k*r .size by ring]
    refine .cons ?_ ((p _).trans (m c))
    simp [step,put,Function.update_comm (show Reg.ptr ≠ .tmp by decide)]

def Builds (r : Bank) (e : Env) (w : ℕ) (a : Cmd) (k : ℕ) (x : Expr) :=
  ∀ s, Runs a k r e s r e (Program.code w x ++ s)

theorem Builds.mono {e : Env} {w : ℕ} {x : Expr} (h : Builds r e w a k x) (p : k ≤ l) :
    Builds r e w a l x := fun s => (h s).mono p

theorem literal {e : Env} {w : ℕ} {xs : List ℚ} (hp : r .ptr = 0)
    (hm : e.mem = table w xs) (ho : Offset r a k i) (hi : i < xs.length) :
    Builds r e w (a ⋉ .load) (k+readTime w i+1) (.lit xs[i]) := by
  intro s
  have p := ho e s 0
  rw [zero_add,show put r .ptr 0 = r by rw [← hp]; exact Function.update_eq_self _ _] at p
  exact p.seq (loadT r e s hp hm hi)
end GraphRegularity.Gate.Addr
