import PartSelect
namespace GraphRegularity.Gate.Trial.Partition.Linear
open Machine Addr Cost PositiveSelector NotesBridge SelectorRun Batch
variable {n b s U : ℕ} {A : QMat n} {d : Fin n → ℕ} {L : DenseOptimizer n}
variable {F : Solver}
open Select (precision header pad padTime padT suffix layout)
inductive Input (α : Type) where
  | pad (s : S)
  | merge (n : ℕ) (s : Copy.State Symbol)
  | erase (n : ℕ) (m t : Store)
  | run (s : State α)
def move (F : Solver) : Input F.S → Option (Input F.S)
  | .pad s =>
    match Addr.step s with
    | some t => some (.pad t)
    | none => match s with
      | .go [] r ⟨m,[],v⟩ [] => some (.merge (r .size) (.flip m [] v))
      | _ => none
  | .merge n s =>
    match Copy.step s with
    | some t => some (.merge n t)
    | none => match s with
      | .done t m => some (.erase n m t)
      | _ => none
  | .erase n m (_::t) => some (.erase n m t)
  | .erase n m [] => some (.run (start F.S n m))
  | .run s => (step F s).map .run
def beginWith (α : Type) (n : ℕ) (h m : Store) := @Input.pad α (.go [pad] (fresh n) ⟨h,[],m⟩ [])
theorem eraseT (n : ℕ) (F : Solver) (m t : Store) :
    Within (move F) (t.length+1) (.erase n m t) (.run (start F.S n m)) := by
  induction t with
  | nil => exact .one rfl
  | cons _ _ ih => exact .cons rfl ih
def totalTime (n b s D U : ℕ) :=
  let w := precision n b D
  let k := (n+1+1)*(w+1)
  padTime n w + (Copy.time k + (k+1+budget n b s D U+1)+1)
theorem machine (h : LP.Input A b) (hn : ∀ p, 0 ≤ A p)
    (hf : Accept F L A d (precision n b (W d)) s U)
    (hs : LP.OutputBound (asLP L) (b+2*W d+1) s) :
    let w := precision n b (W d)
    (Trace.advance (move F))^[totalTime n b s (W d) U] (beginWith F.S n (header w d) (mcode w A)) =
      .run (result F.S b A d (PositiveSelector.select (LP.adapter (asLP L)) A d)) := by
  intro w
  have a := (padT b A d).lift (g:=move F) Input.pad
    (by intro i j e;simp only [move,e])
  have t := (Copy.both (header w d) (suffix w A)).lift (g:=move F) (.merge n)
    (by intro i j e;simp only [move,e])
  have v := eraseT n F (Pack.mem A d w) (header w d)
  have len : (header w d).length = (n+1+1)*(w+1) := by simp only [header,table_length,
    List.length_cons,Addr.row,List.length_map,List.length_finRange]
  rw [len,← layout] at t
  rw [len] at v
  have z := (Within.fromRun (run h hn hf hs)).lift (g:=move F) Input.run
    (by intro i j e;simp only [move,e,Option.map_some])
  exact (a.trans (.cons rfl ((Within.exactT t).trans (.cons rfl (v.trans z))))).run rfl
end GraphRegularity.Gate.Trial.Partition.Linear
