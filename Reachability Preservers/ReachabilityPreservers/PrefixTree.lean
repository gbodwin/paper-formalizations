import ReachabilityPreservers.CombinedLP
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp

namespace ReachabilityPreservers.MDGC
open Finset
abbrev Label (V : Type*) := Bool × V

/-- One gate is a copy of a metric arc and stores its realization. Fork is a
free combination at the same vertex. A leaf represents one endpoint group. -/
inductive Tree (V : Type*) where
  | nil
  | leaf (g : Label V)
  | gate (E : Graph V) (q : ℚ) (child : Tree V)
  | fork (left right : Tree V)

variable {V : Type*} [LinearOrder V] {h : ℕ} {t : Tree V}

def Valid : ℕ → Tree V → Prop
  | _, .nil | _, .leaf _ => True
  | 0, .gate .. => False
  | h+1, .gate _ q a => 0 ≤ q ∧ q ≤ 1 ∧ Valid h a
  | h, .fork a b => Valid h a ∧ Valid h b

def cost : Tree V → ℚ
  | .nil | .leaf _ => 0
  | .gate E q a => q*(E.card+cost a)
  | .fork a b => cost a+cost b

def mass (g : Label V) : Tree V → ℚ
  | .nil => 0
  | .leaf u => if g = u then 1 else 0
  | .gate _ q a => q*mass g a
  | .fork a b => min 1 (mass g a+mass g b)

def hit (g : Label V) : Tree V → ℚ
  | .nil => 0
  | .leaf u => if g = u then 1 else 0
  | .gate _ q a => q*hit g a
  | .fork a b => hit g a + (1-hit g a)*hit g b

def size : Tree V → ℕ
  | .nil | .leaf _ => 1
  | .gate _ _ a => size a + 1
  | .fork a b => size a + size b + 1

def links (E : Graph V) (r : V) (g : Label V) :=
  if g.1 then Reach E r g.2 else Reach E g.2 r

def Sound (G : Graph V) (r : V) (A : Graph V) : Tree V → Prop
  | .nil => True
  | .leaf g => links A r g
  | .gate E _ a => E ⊆ G ∧ Sound G r (A ∪ E) a
  | .fork a b => Sound G r A a ∧ Sound G r A b

omit [LinearOrder V] in
theorem cost_pos (ok : Valid h t) : 0 ≤ cost t := by
  induction t generalizing h with
  | nil | leaf => simp [cost]
  | gate E q a ih =>
    cases h with
    | zero => exact (show False from ok).elim
    | succ h =>
      obtain ⟨l,_,m⟩ := ok
      exact mul_nonneg l (add_nonneg (Nat.cast_nonneg _) (ih m))
  | fork a b ia ib => exact add_nonneg (ia ok.1) (ib ok.2)

theorem range_spec (ok : Valid h t) (g : Label V) :
    0 ≤ mass g t ∧ mass g t ≤ 1 ∧ 0 ≤ hit g t ∧ hit g t ≤ 1 := by
  induction t generalizing h with
  | nil => simp [mass,hit]
  | leaf u => simp only [mass,hit]; split <;> norm_num
  | gate E q a ih =>
    cases h with
    | zero => exact (show False from ok).elim
    | succ h =>
      obtain ⟨l,u,m⟩ := ok
      obtain ⟨w,b,c,d⟩ := ih m
      rw [mass,hit]
      exact ⟨mul_nonneg l w,(mul_le_mul_of_nonneg_left b l).trans (by simpa),
        mul_nonneg l c,(mul_le_mul_of_nonneg_left d l).trans (by simpa)⟩
  | fork a b ia ib =>
    obtain ⟨l,_,u,w⟩ := ia ok.1
    obtain ⟨m,_,x,y⟩ := ib ok.2
    rw [mass,hit]
    refine ⟨le_min zero_le_one (add_nonneg l m),min_le_left _ _,
      add_nonneg u (mul_nonneg (sub_nonneg.mpr w) x),?_⟩
    linarith [mul_le_mul_of_nonneg_left y (sub_nonneg.mpr w)]

/-- Odds of a group hit are at least its routable mass divided by the height. -/
theorem odds (ok : Valid h t) (g : Label V) :
    mass g t*(1-hit g t) ≤ (h : ℚ)*hit g t := by
  induction t generalizing h with
  | nil => simp [mass,hit]
  | leaf u => simp only [mass,hit]; split <;> simp
  | gate E q a ih =>
    cases h with
    | zero => exact (show False from ok).elim
    | succ h =>
      obtain ⟨l,_,m⟩ := ok
      obtain ⟨z,b,c,_⟩ := range_spec m g
      have y : mass g a ≤ (h+1:ℚ)*hit g a := by
        linarith [ih m,mul_le_mul_of_nonneg_right b c]
      rw [mass,hit,Nat.cast_succ]
      calc
        _ ≤ q*mass g a*1 := mul_le_mul_of_nonneg_left
          (sub_le_self _ (mul_nonneg l c)) (mul_nonneg l z)
        _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left y l]
  | fork a b ia ib =>
    obtain ⟨_,_,u,w⟩ := range_spec ok.1 g
    obtain ⟨_,_,x,y⟩ := range_spec ok.2 g
    rw [mass,hit,show 1-(hit g a+(1-hit g a)*hit g b) =
      (1-hit g a)*(1-hit g b) by ring]
    apply le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _)
      (mul_nonneg (sub_nonneg.mpr w) (sub_nonneg.mpr y)))
    linarith [mul_le_mul_of_nonneg_right (ia ok.1) (sub_nonneg.mpr y),
      mul_le_mul_of_nonneg_right (ib ok.2) (sub_nonneg.mpr w),
      mul_nonneg (Nat.cast_nonneg (α := ℚ) h) (mul_nonneg u x)]
end ReachabilityPreservers.MDGC
