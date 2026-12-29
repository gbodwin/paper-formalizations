import Fetch
namespace Steal.Single
open Code
variable {a : Table} {b : Base} {s : Store} {k x y j : Nat} {ρ r : List Nat}

def fixed (k : Nat) : Nat → Op
| 0 => .clear k
| n+1 => fixed k n ;;ₛ .inc k
theorem fixedOK (b : Base) (s : Store) (k n : Nat) :
    Run b (fixed k n) s (putR s k n) [] (n+1) := by
  induction n with
  | zero => exact .clear
  | succ n ih =>
    have z := Run.seq ih (Run.inc (x:=k))
    rw [here,overwrite] at z; exact z

def bitOp (k : Nat) (g : Test) := Op.cond g (.inc k) (.clear k)
theorem bitOK (b : Base) (zero : s k=0) (g : Test) :
    Run b (bitOp k g) s (putR s k (bit (g.holds b s))) [] 2 := by
  cases e : g.holds b s with
  | false => exact .no e .clear
  | true =>
    have z := Run.inc (b:=b) (s:=s) (x:=k)
    rw [zero] at z; exact .yes e z
inductive Bin | read | eq | conj | disj
def Bin.val (a : Table) (x y : Nat) : Bin → Nat
| .read => a.read x y
| .eq => bit (x == y)
| .conj => bit ((x == 1) && (y == 1))
| .disj => bit ((x == 1) || (y == 1))
def Bin.op (k : Nat) : Bin → Op
| .read => fetch k
| .eq => bitOp k (.eq (k+1) (k+2))
| .conj => .cond (.one (k+1)) (bitOp k (.one (k+2))) (.clear k)
| .disj => .cond (.one (k+1)) (.inc k) (bitOp k (.one (k+2)))
theorem binOK (g : Bin) (h : Prefix b a) (zero : s k=0) (cl : ∀ j, k+3 ≤ j → s j=0) :
    Run b (g.op k) s (putR s k (g.val a (s (k+1)) (s (k+2)))) [] (fetchCost.atN a.n+3) := by
  cases g with
  | read => exact (fetchOK h zero cl).more (by omega)
  | eq => exact (bitOK b zero (.eq (k+1) (k+2))).more (by omega)
  | conj | disj =>
    have z := Run.inc (b:=b) (s:=s) (x:=k)
    rw [zero] at z
    have v := bitOK b zero (.one (k+2))
    simp only [Test.holds] at v
    rw [Bin.op,Bin.val]
    cases e : s (k+1) == 1
    · apply Run.no (by exact e)
      first | exact Run.clear.more (by omega) | exact v.more (by omega)
    · apply Run.yes (by exact e)
      first | exact z.more (by omega) | exact v.more (by omega)

structure Ctx (a : Table) (ρ r : List Nat) (s : Store) (k : Nat) : Prop where
  clean : ∀ j, k ≤ j → s j = 0
  live : ∀ j, j ∈ ρ → j < k
  same : ρ.map s = r
  valid : Valid a r
theorem Ctx.skip (c : Ctx a ρ r s k) : Ctx a ρ r s (k+1) :=
  ⟨fun i l => c.clean i (by omega),fun i l => Nat.lt_succ_of_lt (c.live i l),c.same,c.valid⟩
theorem Ctx.write (c : Ctx a ρ r s k) (v : Nat) : Ctx a ρ r (putR s k v) (k+1) := by
  refine ⟨?_,c.skip.live,?_,c.valid⟩
  · intro j e; rw [other _ _ _ _ (by omega),c.clean _ (by omega)]
  · rw [← c.same]; apply List.map_congr_left
    intro j hj; exact other _ _ _ _ (Nat.ne_of_lt (c.live j hj))

def join (k : Nat) (g : Bin) (l r : Op) :=
  ((l ;;ₛ r ;;ₛ g.op k) ;;ₛ .clear (k+2)) ;;ₛ .clear (k+1)
def joinCost (l r : Poly) := Poly.add (.add l (.add r (.add fetchCost (.c 3)))) (.c 2)
theorem joinOK {l m : Op} {u v : Poly} (g : Bin) (h : Prefix b a) (c : Ctx a ρ r s k)
    (left : Run b l s (putR s (k+1) x) [] (u.atN a.n))
    (right : Run b m (putR s (k+1) x) (putR (putR s (k+1) x) (k+2) y) [] (v.atN a.n)) :
    Run b (join k g l m) s (putR s k (g.val a x y)) [] ((joinCost u v).atN a.n) := by
  have cl := ((c.skip.write x).write y).clean
  have z := binOK g h (k:=k) (by rw [other _ _ _ _ (by omega),other _ _ _ _ (by omega),c.clean _ (by omega)]) cl
  rw [here,other _ (k+2) _ (k+1) (by omega),here] at z
  have run := Run.seq left (Run.seq right z)
  exact (run.pop (by omega : k+2 ≠ k) (by simp [putR,c.clean (k+2) (by omega)])).pop
    (by omega : k+1 ≠ k) (c.clean _ (by omega))
end Steal.Single
