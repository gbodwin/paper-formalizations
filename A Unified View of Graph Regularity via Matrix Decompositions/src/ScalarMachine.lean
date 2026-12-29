import ScalarNormal
import ScalarScope
namespace GraphRegularity.Gate.Scalar
open Machine
inductive State where
  | raw (w : ℕ) (t : Raw.State)
  | pad (s : Bool) (t : Pad.State)
  | trim (t : Trim.State)
  | done (v : Word)
deriving Repr
def step : State → Option State
  | .raw w t =>
    match Raw.step t with
    | some u => some (.raw w u)
    | none => match t with
      | .done s p q => some (.pad s (.init w 0 0 p q))
      | _ => none
  | .pad s t =>
    match Pad.step t with
    | some u => some (.pad s u)
    | none => match t with
      | .done w a b => some (.trim (Trim.start w s a b))
      | _ => none
  | .trim t =>
    match Trim.step t with
    | some u => some (.trim u)
    | none => match t with
      | .done v => some (.done v)
      | _ => none
  | _ => none

def start (w : ℕ) (op : Op) (x y : Word) := State.raw w (.input op x y)
def time (w : ℕ) := Raw.cap w + (Pad.time w + (Trim.time w (3*w+1)+1+1)+1)

theorem padded (w : ℕ) (a : Tape) (h : a.length ≤ 3*w+1) :
    val (bits (3*w+1) (val a)) = val a :=
  exactBits ((Mag.magnitude a).trans_le (Nat.pow_le_pow_right (by decide) h))

theorem operate (op : Op) {w : ℕ} {x y : ℚ} (hx : Fits w (rep x)) (hy : Fits w (rep y))
    (hz : Fits w (rep (eval op x y))) :
    Within step (time w) (start w op (word w x) (word w y)) (.done (word w (eval op x y))) := by
  obtain ⟨s,p,r,hp,hr,e,t⟩ := Raw.rawFormula op hx hy
  have h : r.length ≤ 3*w+1 := by omega
  have a := t.lift (g := step) (.raw w) (by intro i j k; simp only [step,k])
  have b := (Pad.run w p r hp h).lift (g := step) (.pad s)
    (by intro i j k; simp only [step,k])
  have eq : mkRat (Mag.signed s (val p)) (val r) = eval op x y := by
    change mkRat (Raw.result s p r).1 (Raw.result s p r).2 = _
    rw [e,value]
  have q := Trim.run w s (bits (3*w+1) (val p)) (bits (3*w+1) (val r)) (by simp)
    _ hz (by rw [padded w p hp,padded w r h,eq])
  rw [size] at q
  have c := q.lift (g := step) State.trim (by intro i j k; simp only [step,k])
  exact ((Within.exactT a).mono (Raw.price op w)).trans (.cons rfl
    ((Within.exactT b).trans (.cons rfl (c.trans (.one rfl)))))
end GraphRegularity.Gate.Scalar
