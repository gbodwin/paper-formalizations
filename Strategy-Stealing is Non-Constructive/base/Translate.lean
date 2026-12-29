import Expr
namespace Steal.Single
open Code Code.Tapes
variable {a : Table} {b : Base} {s : Store} {k N : Nat} {ρ r : List Nat}
def send (k : Nat) := ((counted (k+1) k (.out true) ;;ₛ Op.out false) ;;ₛ Op.clear k)
theorem sendOK (b : Base) (c : Ctx a ρ r s k) (N : Nat) :
    Run b (send k) (putR s k N) s (stream [N]) (N*3+4) := by
  let t := putR s k N
  let S := putR t (k+1)
  have z := iterate (b:=b) (N:=N) (g:=.less (k+1) k) (a:=.out true ;;ₛ .inc (k+1)) (K:=2)
    S (fun i => marks (N-i)) (fun _ => [true]) (by simp [marks])
    (by intro i e; rw [show N-i=N-(i+1)+1 by omega,marksInc]; rfl)
    (by intro i _; simp [S,Test.holds,other _ (k+1) _ k (by omega),t])
    (by
      intro i _
      have z := Run.seq (Run.out (b:=b) (s:=S i) (v:=true)) (Run.inc (x:=k+1))
      simp only [S,here,overwrite] at z; exact z)
  have cl : t (k+1) = 0 := by unfold t; rw [other _ _ _ _ (by omega),c.clean _ (by omega)]
  rw [Nat.sub_zero,show S 0 = t from replace t _ _ cl] at z
  have u := Run.seq (z.thenClear cl) (Run.out (v:=false))
  have e : stream [N] = marks N ++ [false] := by simp [stream]
  rw [e]; exact u.thenClear (c.clean _ (by omega))

def each (k : Nat) (op : Op) := .loop (.input k) (op ;;ₛ .inc k) ;;ₛ .clear k
theorem eachOK {p : Prog} {op : Op} (h : Prefix b a) (c : Ctx a ρ r s k)
    (body : ∀ i, i < a.n → Run b op (putR s k i) (putR s k i) (stream (p.run a (i::r))) N) :
    Run b (each k op) s s (stream ((Prog.loop p).run a r)) (a.n*(N+2)+2) := by
  let P := fun i => stream (p.run a (i::r))
  let R := fun i => (List.finRange (a.n-i)).flatMap fun j => P (i+j.val)
  have next : ∀ i, i < a.n → R i = P i ++ R (i+1) := by
    intro i l
    unfold R
    rw [show a.n-i=a.n-(i+1)+1 by omega,List.finRange_succ]
    simp only [List.flatMap_cons,List.flatMap_map,Fin.val_zero,Fin.val_succ,Nat.add_zero]
    simp only [Nat.add_assoc,Nat.add_comm 1]
  have e := iterate (b:=b) (N:=a.n) (g:=.input k) (a:=op ;;ₛ .inc k) (K:=N+1)
    (putR s k) R P (by simp [R]; intro x; have := x.isLt; omega) next
    (by intro i l; simp only [Test.holds,here]; exact h.test i l)
    (by
      intro i d
      have z := Run.seq (body i d) (Run.inc (x:=k))
      rw [here,overwrite,List.append_nil] at z; exact z)
  have v : R 0 = stream ((Prog.loop p).run a r) := by
    simp [R,P,stream,Prog.run,List.flatMap_assoc]
  rw [v,replace s _ _ (c.clean _ (by omega))] at e
  exact e.thenClear (c.clean _ (by omega))

def build (ρ : List Nat) (k : Nat) : Prog → Op
| .empty => .clear k
| .emit e => expr ρ k e ;;ₛ send k
| .seq p q => build ρ k p ;;ₛ build ρ k q
| .branch e p q => expr ρ k e ;;ₛ .cond (.one k) (.clear k ;;ₛ build ρ k p) (.clear k ;;ₛ build ρ k q)
| .loop p => each k (build (k::ρ) (k+1) p)
def cost : Prog → Poly
| .empty => .c 1
| .emit e => .add (charge e) (.add (.mul (.add .var (.c e.overhead)) (.c 3)) (.c 4))
| .seq p q => .add (cost p) (cost q)
| .branch e p q => .add (charge e) (.add (.add (cost p) (cost q)) (.c 2))
| .loop p => .add (.mul .var (.add (cost p) (.c 2))) (.c 2)
theorem buildOK (h : Prefix b a) (p : Prog) (c : Ctx a ρ r s k) :
    Run b (build ρ k p) s s (stream (p.run a r)) ((cost p).atN a.n) := by
  induction p generalizing ρ r k s with
  | empty =>
    have z := Run.clear (b:=b) (s:=s) (x:=k)
    rw [replace _ _ _ (c.clean _ (by omega))] at z; exact z
  | emit e =>
    apply (Run.seq (exprOK h c e) (sendOK b c _)).more
    simp only [cost,Poly.atN]; have := termBound a r c.valid e; omega
  | seq p q ih jh =>
    rw [Prog.run,stream,List.flatMap_append]; exact .seq (ih c) (jh c)
  | branch e p q ih jh =>
    have z := Run.clear (b:=b) (s:=putR s k (e.val a r)) (x:=k)
    rw [overwrite,replace _ _ _ (c.clean _ (by omega))] at z
    simp only [build,Prog.run,cost,Poly.atN]
    refine Run.seq (exprOK h c e) ?_
    split
    · rename_i eq
      apply Run.yes (by simp [Test.holds,eq])
      exact (Run.seq z (ih c)).more (by omega)
    · rename_i ne
      apply Run.no (by simp [Test.holds,ne])
      exact (Run.seq z (jh c)).more (by omega)
  | loop p ih =>
    apply eachOK h c (p:=p) (N:=(cost p).atN a.n)
    intro i d
    have w := c.write i
    apply ih
    refine ⟨w.clean,?_,by rw [List.map_cons,here,w.same],?_⟩
    · intro j m
      rcases List.mem_cons.mp m with e|e
      · omega
      · exact w.live _ e
    · intro j m
      rcases List.mem_cons.mp m with e|e
      · omega
      · exact c.valid _ e
end Steal.Single
