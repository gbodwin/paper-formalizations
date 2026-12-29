import BinaryOps
namespace Steal.Single
open Code
variable {a : Table} {b : Base} {s : Store} {k : Nat} {ρ r : List Nat}

def expr (ρ : List Nat) (k : Nat) : Term → Op
| .dim => dim k
| .const x => fixed k x
| .idx j => match ρ[j]? with
  | none => .clear k
  | some i => scan k (.less k i)
| .inc e => expr ρ k e ;;ₛ .inc k
| .read e f => join k .read (expr ρ (k+1) e) (expr ρ (k+2) f)
| .eq e f => join k .eq (expr ρ (k+1) e) (expr ρ (k+2) f)
| .conj e f => join k .conj (expr ρ (k+1) e) (expr ρ (k+2) f)
| .disj e f => join k .disj (expr ρ (k+1) e) (expr ρ (k+2) f)
termination_by structural e => e
def charge : Term → Poly
| .dim | .idx _ => .add (.mul .var (.c 2)) (.c 1)
| .const x => .c (x+1)
| .inc e => .add (charge e) (.c 1)
| .read e f | .eq e f | .conj e f | .disj e f => joinCost (charge e) (charge f)
theorem exprOK (h : Prefix b a) (c : Ctx a ρ r s k) (e : Term) :
    Run b (expr ρ k e) s (putR s k (e.val a r)) [] ((charge e).atN a.n) := by
  induction e generalizing k s with
  | dim => exact dimOK h (c.clean _ (by omega))
  | const x => exact fixedOK b s k x
  | idx j =>
    simp only [expr,Term.val,← c.same,List.getElem?_map,charge,Poly.atN]
    cases e : ρ[j]? with
    | none => exact Run.clear.more (by omega)
    | some i =>
      have mem := List.mem_of_getElem? e
      have u := c.live _ mem
      have d := c.valid (s i) (by rw [← c.same]; exact List.mem_map_of_mem mem)
      have z := scanOK (b:=b) (N:=s i) (g:=.less k i) (c.clean k (by omega))
        (by intro j _; simp [Test.holds,other _ k _ i (by omega)])
      exact z.more (by omega)
  | inc e ih =>
    have z := Run.seq (ih c) (Run.inc (x:=k))
    rw [here,overwrite] at z; exact z
  | read e f ih jh =>
    rw [expr,Term.val,charge]
    exact joinOK (u:=charge e) (v:=charge f) (x:=e.val a r) (y:=f.val a r) .read h c (ih c.skip) (jh (c.skip.write (e.val a r)))
  | eq e f ih jh =>
    rw [expr,Term.val,charge]
    exact joinOK (u:=charge e) (v:=charge f) (x:=e.val a r) (y:=f.val a r) .eq h c (ih c.skip) (jh (c.skip.write (e.val a r)))
  | conj e f ih jh =>
    rw [expr,Term.val,charge]
    exact joinOK (u:=charge e) (v:=charge f) (x:=e.val a r) (y:=f.val a r) .conj h c (ih c.skip) (jh (c.skip.write (e.val a r)))
  | disj e f ih jh =>
    rw [expr,Term.val,charge]
    exact joinOK (u:=charge e) (v:=charge f) (x:=e.val a r) (y:=f.val a r) .disj h c (ih c.skip) (jh (c.skip.write (e.val a r)))
end Steal.Single
