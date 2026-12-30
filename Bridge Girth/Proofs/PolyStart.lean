import KeepBudget
set_option autoImplicit false
namespace Bridge.Clean.Quadratic
open Sampling
open scoped Classical
variable {q : Nat} [NeZero q]

open Wing.Option FiniteScope

def before (x y : Label q) :=
  x.1.val<y.1.val ∨ x.1=y.1 ∧ (x.2.1.val<y.2.1.val ∨ x.2.1=y.2.1 ∧ x.2.2<y.2.2)

omit [NeZero q] in
theorem chronological : Strict (before (q:=q)) := by
  constructor
  · intro x;unfold before;omega
  · intro x y z;unfold before;omega
  intro x y h
  have t : ¬ (x.1=y.1 ∧ x.2.1=y.2.1 ∧ x.2.2=y.2.2) :=
    fun e => h (Prod.ext e.1 (Prod.ext e.2.1 e.2.2))
  unfold before
  omega

theorem legal (p : Prime q) (A : Label q → Label q → Prop) :
    Excludes (precedes q) A 2 := by
  intro r m v e n w
  have := w.pos
  have a : m=1 := by omega
  subst m
  exact w.diff 0 w.pos (lemma13 p (w.step 0 w.pos) w.river)

theorem originalSize (p : Prime q) (o : Bool) :
    Starting o (q^3) (3*q^2) 2 (q^4) := by
  obtain ⟨a,b,c⟩ := lengths q
  apply FiniteScope.original.mpr
  cases o
  · exact ⟨_,_,_,All,_,_,_,rfl,data,legal p _,a,b,c⟩
  exact ⟨_,_,_,before,_,_,_,chronological,data,legal p _,a,b,c⟩

theorem sampled (h : Prime q) (o : Bool) {n p : Nat} (a : n≤q^3) (b : p≤3*q^2) :
    ∃ T, Starting o n p 2 T ∧ n*p≤3*q*T := by
  obtain ⟨T,u,f⟩ := Budget.subsample (originalSize h o) a b
  refine ⟨T,u,Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos (Nat.pos_of_ne_zero (NeZero.ne q)) (n:=4))⟩
  apply Nat.le_trans f
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
  exact Nat.le_of_eq (by ac_rfl)
end Bridge.Clean.Quadratic
