import ScalarFormula
import RMatrix
import WordPivot
namespace GraphRegularity.Gate.Raw
open Machine Cost
/-- One raw call in the postorder traversal. Its operands here are
the canonical child results. No reduction step is implicit in step. -/
def site (w : ℕ) (op : Op) (x y : Expr) : Prop :=
  ∃ (s : Bool) (p r : Tape),
    result s p r = (raw w op (Expr.run w x).1 (Expr.run w y).1).1 ∧
    mkRat (Mag.signed s (val p)) (val r) = (Expr.binary op x y).value ∧
    Trace step (time op w) (.input op (word w x.value) (word w y.value)) (.done s p r)
def sites (w : ℕ) : Expr → Prop
  | .lit _ => True
  | .binary op x y => sites w x ∧ sites w y ∧ site w op x y
def clocks (w : ℕ) : Expr → ℕ
  | .lit _ => 0
  | .binary op x y => clocks w x + clocks w y + time op w
def cap (w : ℕ) := 12*w^2+34*w+24

theorem everywhere {b k : ℕ} {e : Expr} (h : Expr.Small b e) (hk : e.ops ≤ k) :
    let w := Expr.width k b + 1
    sites w e ∧ clocks w e ≤ k * cap w := by
  intro w
  suffices res : sites w e ∧ clocks w e ≤ e.ops * cap w from
    ⟨res.1,res.2.trans (Nat.mul_le_mul_right _ hk)⟩
  induction e with
  | lit x => exact ⟨trivial,Nat.zero_le _⟩
  | binary op x y ix iy =>
    rw [Expr.ops] at hk
    obtain ⟨sx,cx⟩ := ix h.1 (by omega)
    obtain ⟨sy,cy⟩ := iy h.2 (by omega)
    have a : Expr.width x.ops b ≤ Expr.width k b := by unfold Expr.width; gcongr; omega
    have d : Expr.width y.ops b ≤ Expr.width k b := by unfold Expr.width; gcongr; omega
    have hx := fits_bits ((Expr.valBits (e := x) h.1).mono a)
    have hy := fits_bits ((Expr.valBits (e := y) h.2).mono d)
    obtain ⟨s,p,r,_,_,g,t⟩ := rawFormula op hx hy
    refine ⟨⟨sx,sy,s,p,r,?_,?_,t⟩,?_⟩
    · unfold w
      rw [(Expr.run_ok h.1 a).1,(Expr.run_ok h.2 d).1,g,(raw_spec op hx hy).1]
    · change mkRat (result s p r).1 (result s p r).2 = _
      rw [g,value]; rfl
    · rw [clocks,Expr.ops,Nat.succ_mul,add_mul]
      exact Nat.add_le_add (Nat.add_le_add cx cy) (price op w)

variable {n b : ℕ} {M : MatrixQ n} {u : DistQ n} {x y : VecQ n}
theorem pivotSites (hm : ∀ p, Bits b (M p:ℝ)) (hu : ∀ i, Bits b (u i:ℝ))
    (hx : ∀ i, Bits b (x i:ℝ)) (hy : ∀ i, Bits b (y i:ℝ)) (z : Bool) (i : Bool × Fin n) :
    let w := precision n b
    let e := adjust M u x y z i
    sites w e ∧ clocks w e ≤ adjOps n * cap w := by
  obtain ⟨a,c⟩ := adjustment M u x y hm hu hx hy z i
  exact everywhere a c

open Occ.Word
theorem residualSites (P : Occ.Part (Fin n)) (ha : WL.Sized b M) (hd : WL.Sized b u)
    (p : Fin n × Fin n) :
    let w := Expr.width (residualOps n) b + 1
    let e := residualE P M u p
    e.value = (RefineRun.entry M u P.f p).1 ∧ sites w e ∧ clocks w e ≤ residualOps n * cap w := by
  obtain ⟨a,c⟩ := residual_valid P ha hd p
  exact ⟨residual_eq P M u p,everywhere a c⟩
end GraphRegularity.Gate.Raw
