import PathDiscrepancy.MachineWord

namespace PathDiscrepancy.Search.Word
open Ordered
variable {V R : Type*} [DecidableEq V] {d b : ℕ}

def step (a : V → V → Prop) [DecidableRel a] (u : V → V → BitVec d)
    (t : V) (T : List (List V)) (x : V) :=
  let (q,c) := choose u (choices a x t T)
  (q,1+2*T.length+c)

def build (a : V → V → Prop) [DecidableRel a] (u : V → V → BitVec d)
    (L : List V) (t : V) : ℕ → List (List V) × ℕ
  | 0 => ([],0)
  | h+1 =>
    let (T,c) := build a u L t h
    let outs := L.map (step a u t T)
    (outs.map Prod.fst,c+(outs.map Prod.snd).sum)

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {a : V → V → Prop} [DecidableRel a] {L : List V} {h : ℕ}
variable {w : V → V → R} {r : R} {z : V → V → ℤ}

theorem step_eq (pos : 0 < r) (repr : ∀ x y, (z x y : R) = r*w x y)
    (scale : ∀ x y, (z x y).natAbs ≤ 2^b) (le : h ≤ L.length) (t x : V) :
    step a (encode (width L.length b) z) t (layer a w L t h) x =
      (advance a w t (layer a w L t h) x,roundWork a w t (layer a w L t h) x) := by
  have lim : ∀ p ∈ choices a x t (layer a w L t h),
      (cost z p).natAbs < 2^(L.length+1+b) := by
    intro p hp
    have len : p.length ≤ L.length+1 := by
      by_cases e : p = []
      · simp [e]
      exact (choices_valid (layer_valid a w L t h) hp e).1.trans (Nat.succ_le_succ le)
    apply (cost_limit scale p).trans_lt
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_right (len.trans_lt Nat.lt_two_pow_self) (Nat.two_pow_pos _)
  unfold step
  rw [select pos repr lim]
  rfl

theorem build_eq (pos : 0 < r) (repr : ∀ x y, (z x y : R) = r*w x y)
    (scale : ∀ x y, (z x y).natAbs ≤ 2^b) (le : h ≤ L.length) (t : V) :
    build a (encode (width L.length b) z) L t h = (layer a w L t h,buildWork a w L t h) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    have l := Nat.le_of_succ_le le
    rw [build,ih l,layer,buildWork]
    simp only [List.map_map, Function.comp_def,step_eq pos repr scale l]

end PathDiscrepancy.Search.Word
