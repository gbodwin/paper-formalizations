import KeyEval
import KeyTurn
import RoundSixteen
namespace GraphRegularity.Gate.Key.Finish
open Machine TableRun
inductive State where
  | tree (g : Tape) (x : Post.State)
  | read (g : Tape) (a : Addr.Bank) (s : Store) (d : Rows) (x : Pile.Move)
  | turn (g : Tape) (a : Addr.Bank) (s : Store) (d : Rows) (x : Turn.State)
  | scan (q : ℕ) (s : Store) (d : Rows) (x : Run.State)
def step (m b : Bool) : State → Option State
  | .tree g x =>
    match Post.step x with
    | some y => some (.tree g y)
    | none => match x with
      | .next a s d [] p => some (.read g a s d (.pop p []))
      | _ => none
  | .read g a s d x =>
    match Pile.step x with
    | some y => some (.read g a s d y)
    | none => match x with
      | .down [] l => some (.turn g a s d (.drop l))
      | _ => none
  | .turn g a s d x =>
    match Turn.step x with
    | some y => some (.turn g a s d y)
    | none => match x with
      | .done l => some (.scan (a .q) s d (Run.beginRun (a .size) l g))
      | _ => none
  | .scan q s d x => (Run.step m b x).map (.scan q s d)
variable {n r B D : ℕ} {w : DistQ n} (C : Fin r → Cut (Fin n)) (m b : Bool)
def start (w : DistQ n) (B D : ℕ) (t : Dynamic.Tree (Fin n)) (g : Tape) :=
  State.tree g (Post.atPC C w B D (Post.code t) [])
def over (w : DistQ n) (B D : ℕ) (x : Run.State) :=
  State.scan (r*2) (mem B w D) (fields C) x
def setup (n r B D : ℕ) :=
  2*n*Post.cost n r B D + (capacity n D r+1+1) + (Turn.time n r D+1) + 1
theorem prepare [NeZero n] (h : Input B D w) (t : Dynamic.Tree (Fin n)) (hv : Dynamic.Valid t)
    (g : Tape) :
    Within (step m b) (setup n r B D) (start C w B D t g)
      (over C w B D (Run.beginRun n (Pool.input (vs n) (build w C D t).1) g)) := by
  let a := bank n r
  let s := mem B w D
  let d := fields C
  have ht := Post.size t hv
  have hc : (Dynamic.nodes t).card ≤ n := by simpa using Finset.card_le_univ (Dynamic.nodes t)
  have u := ((Post.evaluate C h t [] []).mono
    (Nat.mul_le_mul_right _ (show Post.nodes t ≤ 2*n by omega))).lift
    (g := step m b) (.tree g) (by intro i j e; simp only [step,e])
  rw [List.append_nil] at u
  have v := ((Within.exactT (Pile.takeT (frame C w D t) [])).mono
    (Nat.succ_le_succ (space C w D t))).lift (g := step m b) (.read g a s d)
    (by intro i j e; simp only [step,e])
  have z := (Turn.convert C w D t).lift (g := step m b) (.turn g a s d)
    (by intro i j e; simp only [step,e])
  exact ((u.trans (.cons rfl v)).trans (.cons rfl z)).trans (.one rfl)
end GraphRegularity.Gate.Key.Finish
