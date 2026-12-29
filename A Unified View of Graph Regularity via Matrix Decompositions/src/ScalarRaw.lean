import ScalarSum
import RoundCopy
import GateSigned
namespace GraphRegularity.Gate.Raw
open Machine
inductive State where
  | input (op : Op) (x y : Word)
  | dual (s : Bool) (c d : Tape) (u : MulState)
  | bottom (s : Bool) (p : Tape) (u : MulState)
  | first (i j : Bool) (x y d : Tape) (z : Copy.State Bool)
  | second (i j : Bool) (x y u v : Tape) (z : Copy.State Bool)
  | denom (i j : Bool) (x y c d : Tape) (z : MulState)
  | left (i j : Bool) (y c r : Tape) (z : MulState)
  | right (i j : Bool) (p r : Tape) (z : MulState)
  | sum (i j : Bool) (r : Tape) (z : Mag.State)
  | done (s : Bool) (p r : Tape)
deriving Repr

def step : State → Option State
  | .input op x y =>
    match op with
    | .mul => some (.dual (xor x.neg y.neg) x.den y.den (startMul x.num y.num))
    | .div => some (.dual (xor x.neg y.neg) y.num x.den (startMul x.num y.den))
    | .plus => some (.first x.neg y.neg x.num y.num y.den (.flip x.den [] []))
    | .minus => some (.first x.neg (!y.neg) x.num y.num y.den (.flip x.den [] []))
  | .dual s c d z =>
    match mulStep z with
    | some t => some (.dual s c d t)
    | none => match z with
      | .out p => some (.bottom s p (startMul c d))
      | _ => none
  | .bottom s p z =>
    match mulStep z with
    | some t => some (.bottom s p t)
    | none => match z with
      | .out r => some (.done s p r)
      | _ => none
  | .first i j x y d z =>
    match Copy.step z with
    | some t => some (.first i j x y d t)
    | none => match z with
      | .done u v => some (.second i j x y u v (.flip d [] []))
      | _ => none
  | .second i j x y u v z =>
    match Copy.step z with
    | some t => some (.second i j x y u v t)
    | none => match z with
      | .done c d => some (.denom i j x y u c (startMul v d))
      | _ => none
  | .denom i j x y c d z =>
    match mulStep z with
    | some t => some (.denom i j x y c d t)
    | none => match z with
      | .out r => some (.left i j y c r (startMul x d))
      | _ => none
  | .left i j y c r z =>
    match mulStep z with
    | some t => some (.left i j y c r t)
    | none => match z with
      | .out p => some (.right i j p r (startMul y c))
      | _ => none
  | .right i j p r z =>
    match mulStep z with
    | some t => some (.right i j p r t)
    | none => match z with
      | .out q => some (.sum i j r (Mag.init p q))
      | _ => none
  | .sum i j r z =>
    match Mag.step i j z with
    | some t => some (.sum i j r t)
    | none => match z with
      | .done s p => some (.done s p r)
      | _ => none
  | _ => none

def code (w k : ℕ) := (bits w k).reverse

theorem timesT (w a b : ℕ) (ha : a < 2^w) (hb : b < 2^w) :
    ∃ r : Tape, r.length = 3*w ∧ val r = a*b ∧
      Trace mulStep (mulBudget w) (startMul (code w a) (code w b)) (.out r) := by
  obtain ⟨r,l,v,t⟩ := product (code w a) (code w b) w (by simp [code]) (by simp [code])
  exact ⟨r,l,by simpa [code,exactBits ha,exactBits hb] using v,t⟩

def two (w : ℕ) := mulBudget w+(mulBudget w+1+1)
def three (w : ℕ) := Copy.time w + (Copy.time w +
  (mulBudget w+(mulBudget w+(mulBudget w+(Mag.time (3*w)+1+1)+1)+1)+1)+1)

theorem dualT (w a b c d : ℕ) (s : Bool)
    (ha : a < 2^w) (hb : b < 2^w) (hc : c < 2^w) (hd : d < 2^w) :
    ∃ p r : Tape, p.length = 3*w ∧ r.length = 3*w ∧ val p = a*b ∧ val r = c*d ∧
      Trace step (two w) (.dual s (code w c) (code w d) (startMul (code w a) (code w b)))
        (.done s p r) := by
  obtain ⟨p,u,v,t⟩ := timesT w a b ha hb
  obtain ⟨r,k,l,z⟩ := timesT w c d hc hd
  have x := t.lift (g := step) (.dual s (code w c) (code w d))
    (by intro i j e; simp only [step,e])
  have y := z.lift (g := step) (.bottom s p) (by intro i j e; simp only [step,e])
  exact ⟨p,r,u,k,v,l,x.trans (.cons rfl (y.trans (.cons rfl (.refl _))))⟩
end GraphRegularity.Gate.Raw
