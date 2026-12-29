import KeyQuery
import KeyPort
namespace GraphRegularity.Gate.Blocks.Ask
open Addr Machine Weak
inductive State (α : Type) where
  | exec (x : S)
  | drop (a : Bank) (m : Store) (g : Rows) (d : Store) (first : Bool)
  | copy (a : Bank) (g : Rows) (d : Store) (x : Copy.State Symbol)
  | solve (g : Rows) (m : Store) (x : Q α)
variable {α : Type} (o : Port α)
def step : State α → Option (State α)
  | .exec s =>
    match Addr.step s with
    | some u => some (.exec u)
    | none => match s with
      | .go [] a e [] => some (.drop a e.mem e.grid e.out true)
      | _ => none
  | .drop a m (some _::g) d z => some (.drop a m g d z)
  | .drop a m (none::g) d true => some (.drop a m g d false)
  | .drop a m (none::g) d false => some (.copy a g d (.flip m [] []))
  | .copy a g d x =>
    match Copy.step x with
    | some y => some (.copy a g d y)
    | none => match x with
      | .done m t => some (.solve g m (.call a t [] (o.send d)))
      | _ => none
  | .solve g m x => (Weak.move o x).map (.solve g m)
  | _ => none
def start (a : Bank) (m : Store) (g : Rows) : State α :=
  .exec (.go [generate ⋉ base 5] a ⟨m,g,[]⟩ [])
theorem skip (a : Bank) (m d : Store) (x : Tape) (s : Rows) (z : Bool) :
    Trace (step o) x.length (.drop a m (row x ++ s) d z) (.drop a m (none::s) d z) := by
  induction x with
  | nil => exact .refl _
  | cons _ _ ih => exact .cons rfl ih

variable {n b j U : ℕ} {q : OracleQ n} {d : Data n}
def time (n b U : ℕ) :=
  let w := resWidth n b
  queryTime n b + baseTime n 5 + 1 + (n+1+1) + (n+1) + Copy.time (memSize n w) + (serve n b U+1)
def amount (q : OracleQ n) (M : MatrixQ n) := (RefineRun.readCut M (q M)).1
theorem run (P : Occ.Part (Fin n)) (x : Fin P.k × Fin P.k) (s : Rows)
    (ho : Contract o q (resWidth n b) j U) (hj : j ≤ b) (h : WL.Sized j d.M) :
    let w := resWidth n b
    let M := localM P x d.M
    Within (step o) (time n b U)
      (start (fresh n) (memory w d) (reply (pair P x) ++ s))
      (.solve s (memory w d) (.out (fresh n) (reply (q M)) (record w (amount q M)))) := by
  intro w M
  let e : Env := ⟨memory w d,reply (pair P x) ++ s,[]⟩
  let m := memory w d
  let u := mcode w M
  let a := slot n
  have z := query P x (d := d) (h.mono hj) (e := e) rfl s rfl
  have t := baseT (loopReady n).toReady 5 (store e u) [] 0
  rw [zero_add,show put (fresh n) .ptr 0 = fresh n from Function.update_eq_self _ _] at t
  have f := ((z.seq t) []).lift (g := step o) State.exec
    (by intro i l h'; simp only [step,h'])
  have r := skip o a m u (group P x.1) (row (group P x.2) ++ s) true
  have l := skip o a m u (group P x.2) s false
  have g := (Copy.clone m).lift (g := step o) (.copy a s u)
    (by intro i k p; simp only [step,p])
  have y := (answer ho hj d M (small P x (d := d) h)).lift (g := step o) (.solve s m)
    (by intro i k p; simp only [step,p,Option.map_some])
  have fix : store e u = ⟨m,row (group P x.1) ++ (row (group P x.2) ++ s),u⟩ := by
    simp [e,store,reply_eq,m]
  rw [fix] at f
  rw [show m.length = memSize n w from memLen _ _] at g
  simp only [group,List.length_map,List.length_finRange] at r l
  exact ((((f.trans (.cons rfl ((Within.exactT r).trans (.one rfl)))).trans
    ((Within.exactT l).trans (.one rfl))).trans (.exactT g)).trans (.cons rfl y))
end GraphRegularity.Gate.Blocks.Ask
