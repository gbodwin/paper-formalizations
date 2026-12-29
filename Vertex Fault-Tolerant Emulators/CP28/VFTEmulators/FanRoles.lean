import VFTEmulators.FanSupply
namespace VFTEmulators.Gadget
open Finset N FilterFan
open scoped Classical ENNReal
noncomputable section
variable {m p : ℕ} (J : Net m) (R : Finset (Coin (N m p)))

inductive Role where
 | U | V | Hub | Z | P | T | X | A | Y | I
 deriving DecidableEq
open Role
instance : Fintype Role := ⟨{U,V,Hub,Z,P,T,X,A,Y,I}, by intro i; cases i <;> simp⟩
def role : N m p → Role
 | .u => U | .v => V | .w => Hub | .z => Z | .r => P | .t => T
 | .x _ => X | .a _ => A | .y _ => Y | .iso _ => I
def digit : Role → Role → ℕ
 | U,Hub | Hub,U | U,P | P,U | U,T | T,U | U,Z | Z,U => 1
 | Z,Y | Y,Z | Hub,X | X,Hub | Hub,A | A,Hub => 2
 | P,X | X,P => 3
 | T,X | X,T => 4
 | V,Y | Y,V => 5
 | A,Y | Y,A => 6
 | U,X | X,U => 7
 | _,_ => 0
def wide : Role → Bool | X | A | Y => true | _ => false
def origin (c : Role) := if wide c then 40 else 0
def step (b c : Role) := if digit b c = 6 then 5 else origin c
def special (b c : Role) : Bool :=
  (b == X && c == Y) || (b == Y && c == X)
def benign (b c : Role) : Bool :=
  b == c || b == Hub || b == Z || c == Hub || c == Z ||
    (b == V && (c == Y || c == A)) || (c == V && (b == Y || b == A)) || (wide b && wide c)
def shape (q : Coin (N m p)) : Coin Role :=
  (role q.1,role q.2.1,role q.2.2.1,q.2.2.2.map role)
def tax {D : Type} (q : Coin D) : ℕ := if q.2.2.2.isSome then 0 else 42
def expo (q : Coin Role) := origin q.1 + step q.1 q.2.2.1 +
  (match q.2.2.2 with
   | none => step q.2.2.1 q.2.1
   | some d => step q.2.2.1 d + step d q.2.1) + tax q
def graphTest (f : ℕ → Bool) (q : Coin Role) : Bool :=
  f (digit q.1 q.2.2.1) && match q.2.2.2 with
  | none => f (digit q.2.2.1 q.2.1)
  | some d => f (digit q.2.2.1 d) && f (digit d q.2.1)
def xy (q : Coin Role) := special q.1 q.2.1
def bad (q : Coin Role) := !benign q.1 q.2.1 || (xy q && !graphTest (· < 7) q)
def test (q : Coin Role) : Bool :=
  !graphTest (0 < ·) q || (decide (expo q ≤ 122) &&
  (!bad q || decide (expo q ≤ 82)) &&
  (!xy q || (decide (expo q ≤ 85) && !graphTest (· < 6) q)))
def roles := [U,V,Hub,Z,P,T,X,A,Y,I]
def check1 (b : Role) := roles.all fun c => roles.all fun d =>
  test (b,c,d,none) && roles.all fun e => test (b,c,d,some e)
set_option maxHeartbeats 2500000 in
theorem exhaustive (q : Coin Role) : test q = true := by
  have all (c : Role) : c ∈ roles := by cases c <;> simp [roles]
  obtain ⟨b,c,d,e⟩ := q
  have ok : check1 b = true := by cases b <;> decide +kernel
  have z := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp ok c (all _)) d (all _))
  cases e with
  | none => exact z.1
  | some i => exact List.all_eq_true.mp z.2 i (all _)

end
end VFTEmulators.Gadget
