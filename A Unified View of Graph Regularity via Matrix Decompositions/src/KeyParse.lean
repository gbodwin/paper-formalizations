import KeyPost
namespace GraphRegularity.Gate.Key.Post
open Machine Pile
variable (a : Addr.Bank) (m : Store) (g : Rows) (p : Prog) (s : Stack)
theorem parseT (i : Option ℕ) (k j : ℕ) :
    Trace step k (.parse a m g (unary k ++ p) s i j)
      (.parse a m g (.sep::p) s i (j+k)) := by
  induction k generalizing j with
  | zero => exact .refl _
  | succ k ih =>
    rw [show j + (k+1) = j+1+k by omega,unary,List.replicate_succ]
    exact .cons rfl (ih _)

variable {n r b D : ℕ} {w : DistQ n} (C : Fin r → Cut (Fin n))
def leafTime (n D r : ℕ) := n+1+1+((n+1)+(Leaf.time n+(capacity n D r+1+1+1)))
theorem save (w : DistQ n) (D : ℕ) (t : Dynamic.Tree (Fin n)) :
    let l := frame C w D t
    Within step (capacity n D r+1+1) (.put a m g p (.push l (none::s)))
      (.next a m g p (pack l s)) := by
  intro l
  have z := (putT l (none::s)).lift (g := step) (.put a m g p)
    (by intro x y h; simp only [step,h])
  exact ((Within.exactT z).mono (Nat.succ_le_succ (space C w D t))).trans (.one rfl)
theorem leaf (w : DistQ n) (D : ℕ) (v : Fin n) :
    Within step (leafTime n D r) (.next a m g (code (.leaf v) ++ p) s)
      (.next a m g p (pack (frame C w D (.leaf v)) s)) := by
  have x := parseT a m g (unary v.val ++ p) s none n 0
  have y := parseT a m g p s (some n) v.val 0
  rw [zero_add] at x y
  have z := (Leaf.construct C w D v).lift (g := step) (.base a m g p s)
    (by intro i j h; simp only [step,h])
  rw [code,List.cons_append,List.append_assoc]
  exact (Within.cons (x := .next a m g (.leaf :: (unary n ++ (unary v.val ++ p))) s) (f := step) rfl ((Within.exactT x).trans (.one rfl))).trans
    ((((Within.exactT y).mono v.isLt.le).trans (.one rfl)).trans
      (z.trans (.cons rfl (save a m g p s C w D _))))
end GraphRegularity.Gate.Key.Post
