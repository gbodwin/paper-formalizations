import Sweep
namespace Steal.Single
open Code
inductive Test
| less (x y : Nat)
| eq (x y : Nat)
| one (x : Nat)
| input (x : Nat)

namespace Test
variable {n : Nat}
def width : Test → Nat
| .less x y | .eq x y => x+y+1
| .one x | .input x => x+1
def distance (s : Store) : Test → Nat
| .less x y | .eq x y => min (s x) (s y)
| .one _ => 1
| .input x => s x
def holds (b : Base) (s : Store) : Test → Bool
| .less x y => decide (s x < s y)
| .eq x y => s x == s y
| .one x => s x == 1
| .input x => b.read (s x) == some true
def go : Test → Cell n → Bool
| .less x y | .eq x y => fun c => !(hot x c || hot y c)
| .one _ => Cell.home
| .input x => fun c => !hot x c
def check : Test → Cell n → Bool
| .less _ y => fun c => !hot y c
| .eq x y => fun c => hot x c && hot y c
| .one x => hot x
| .input _ => fun c => c.input == some true

theorem probe (t : Test) (b : Base) (s : Store) (o : Bits) (w : t.width ≤ n) :
    Exec (seek t.go) (view n b s o 0) (view n b s o (t.distance s)) (2*t.distance s+1) ∧
    t.check (view n b s o (t.distance s)).get = t.holds b s := by
  constructor
  · apply forward
    intro i h
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_iff]
    cases t with
    | less x y | eq x y =>
      simp only [width,distance] at w h
      simp [go,regAt b s o i x (by omega : x<n),regAt b s o i y (by omega : y<n),distance]
      omega
    | one x => simp [go,distance] at *
    | input x =>
      simp only [width,distance] at w h
      simp [go,regAt b s o i x (by omega : x<n),distance]
      omega
  · apply Bool.eq_iff_iff.mpr
    cases t with
    | less x y | eq x y =>
      simp only [width] at w
      simp [check,regAt b s o _ x (by omega : x<n),regAt b s o _ y (by omega : y<n),
        distance,holds] <;> omega
    | one x =>
      simp only [width] at w
      simp [check,regAt b s o _ x (by omega : x<n),distance,holds ]; omega
    | input x => simp [check,distance,holds]
end Test

inductive Op
| inc (x : Nat)
| clear (x : Nat)
| out (v : Bool)
| seq (a b : Op)
| cond (t : Test) (a b : Op)
| loop (t : Test) (a : Op)
infixr:60 " ;;ₛ " => Op.seq
def Op.width : Op → Nat
| .inc x | .clear x => x+1
| .out _ => 0
| .seq a b => a.width + b.width
| .cond t a b => t.width + a.width + b.width
| .loop t a => t.width + a.width
def lower {n : Nat} : Op → Script n
| .inc x => inc x
| .clear x => clearR x
| .out v => emit v
| .seq a b => .seq (lower a) (lower b)
| .cond t a b => .seq (seek t.go) (.cond t.check (.seq back (lower a)) (.seq back (lower b)))
| .loop t a => .seq (seek t.go)
    (.seq (.loop t.check (.seq back (.seq (lower a) (seek t.go)))) back)

inductive Run (b : Base) : Op → Store → Store → Bits → Nat → Prop
| inc {s x} : Run b (.inc x) s (putR s x (s x+1)) [] 1
| clear {s x} : Run b (.clear x) s (putR s x 0) [] 1
| out {s v} : Run b (.out v) s s [v] 1
| seq {a c s t u p q i j} : Run b a s t p i → Run b c t u q j →
    Run b (.seq a c) s u (p++q) (i+j)
| yes {g a c s t p i} : g.holds b s = true → Run b a s t p i → Run b (.cond g a c) s t p (i+1)
| no {g a c s t p i} : g.holds b s = false → Run b c s t p i → Run b (.cond g a c) s t p (i+1)
| done {g a s} : g.holds b s = false → Run b (.loop g a) s s [] 1
| again {g a s t u p q i j} : g.holds b s = true → Run b a s t p i →
    Run b (.loop g a) t u q j → Run b (.loop g a) s u (p++q) (i+j+1)
| more {a s t p i j} : Run b a s t p i → i ≤ j → Run b a s t p j
end Steal.Single
