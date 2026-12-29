import RoundMinimum
import RoundFlags
import BitRound
namespace GraphRegularity.Gate.Change
open Occ
def live : Stack.Device → Option Stack.Device
  | .compact [] [] ⟨.stop,[],[],0,0,_⟩ => none
  | d => some (Stack.advance d)
theorem live_eq : Trace.advance live = Stack.advance := by
  funext d
  unfold Trace.advance live
  split <;> rfl

inductive State where
  | min (cur best cuts : Rows) (z : Minimum.State)
  | drop (cur old cuts : Rows) (s : Store)
  | fork (cuts : Rows) (s : Store) (z : Copy.State (Option Bool))
  | label (best : Rows) (s : Store) (z : Stack.Device)
  | done (cur best : Rows) (s : Store)

def step (first : Bool) : State → Option State
  | .min a b c z =>
    match Minimum.step first z with
    | some t => some (.min a b c t)
    | none => match z with
      | .done s true => some (.drop a b c s)
      | .done s false => some (.label b s (.load a c []))
      | _ => none
  | .drop a (_::b) c s => some (.drop a b c s)
  | .drop a [] c s => some (.fork c s (.flip a [] []))
  | .fork c s z =>
    match Copy.step z with
    | some t => some (.fork c s t)
    | none => match z with
      | .done a b => some (.label b s (.load a c []))
      | _ => none
  | .label b s z =>
    match live z with
    | some t => some (.label b s t)
    | none => match z with
      | .compact [] [] ⟨.stop,[],[],0,0,v⟩ => some (.done v b s)
      | _ => none
  | .done .. => none

theorem dropT (f : Bool) (a b c : Rows) (s : Store) :
    Trace (step f) (b.length+1) (.drop a b c s) (.fork c s (.flip a [] [])) := by
  induction b with
  | nil => exact .cons rfl (.refl _)
  | cons _ _ ih => exact .cons rfl ih

def size (n : ℕ) := n*(n+1)
def hand (n : ℕ) := size n + 1 + (Copy.time (size n)+1)+1
theorem switchT (f k : Bool) (a b c : Rows) (s : Store) (n : ℕ)
    (ha : a.length ≤ size n) (hb : b.length ≤ size n) :
    Within (step f) (hand n) (.min a b c (.done s k))
      (.label (if k then a else b) s (.load a c [])) := by
  cases k with
  | false =>
    have h : Within (step f) 1 (.min a b c (.done s false)) (.label b s (.load a c [])) :=
      .one rfl
    exact h.mono (Nat.le_add_left _ _)
  | true =>
    have x := dropT f a b c s
    have y := (Copy.clone a).lift (g := step f) (.fork c s)
      (by intro i j e; simp only [step,e])
    have t : Within (step f) (b.length+1+(Copy.time a.length+1)+1)
        (.min a b c (.done s true)) (.label a s (.load a c [])) :=
      .cons rfl ((Within.exactT x).trans ((Within.exactT y).trans (.one rfl)))
    exact t.mono (by unfold hand Copy.time; gcongr)

def time (n w : ℕ) := Minimum.time w + (hand n + (Stack.bound n + 1))
def start (a b c : Rows) (old news : Store) := State.min a b c (Minimum.beginMin old news)
theorem transition (n w : ℕ) (f : Bool) (a b c t : Rows) (x y : ℚ)
    (ha : a.length ≤ size n) (hb : b.length ≤ size n)
    (hx : Machine.Fits w (Machine.rep x)) (hy : Machine.Fits w (Machine.rep y))
    (ht : Stack.advance^[Stack.bound n] (.load a c []) = Stack.clean t) :
    let k := f || !decide (x ≤ y)
    Within (step f) (time n w) (start a b c (record w x) (record w y))
      (.done t (if k then a else b) (if k then record w y else record w x)) := by
  intro k
  let s := if k then record w y else record w x
  have u := (Minimum.choose f w x y hx hy).lift (g := step f) (.min a b c)
    (by intro i j e; simp only [step,e])
  have v := switchT f k a b c s n ha hb
  rw [← live_eq] at ht
  have r := (Within.fromRun ht).lift (g := step f) (.label (if k then a else b) s)
    (by intro i j e; simp only [step,e])
  exact (Within.exactT u).trans (v.trans (r.trans (.one rfl)))
end GraphRegularity.Gate.Change
