import SelectInput
namespace GraphRegularity.Gate.Select
open Addr Machine PositiveSelector NotesBridge SelectorRun Cost
variable {n b s : ℕ} {A : QMat n} {d : Fin n → ℕ} {F : Pack.Port} {L : DenseOptimizer n}
inductive Input where
  | pad (s : S)
  | merge (n : ℕ) (s : Copy.State Symbol)
  | erase (n : ℕ) (m t : Store)
  | run (s : State)
def move (F : Pack.Port) : Input → Option Input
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
  | .erase n m [] => some (.run (start n m))
  | .run s => (step F s).map .run
def beginWith (n : ℕ) (h m : Store) := Input.pad (.go [pad] (fresh n) ⟨h,[],m⟩ [])
theorem erase (n : ℕ) (F : Pack.Port) (m t : Store) :
    Within (move F) (t.length+1) (.erase n m t) (.run (start n m)) := by
  induction t with
  | nil => exact .one rfl
  | cons _ _ ih => exact .cons rfl ih
def totalTime (n b s D : ℕ) :=
  let w := precision n b D
  let k := (n+1+1)*(w+1)
  padTime n w + (Copy.time k + (k+1+budget n b s D+1)+1)
theorem machine (h : LP.Input A b) (hn : ∀ p, 0 ≤ A p)
    (hf : Pack.Responds F L (precision n b (W d)) s)
    (hs : LP.OutputBound (asLP L) (b+2*W d+1) s) :
    let w := precision n b (W d)
    (Trace.advance (move F))^[totalTime n b s (W d)] (beginWith n (header w d) (mcode w A)) =
      .run (result b A d (PositiveSelector.select (LP.adapter (asLP L)) A d)) := by
  intro w
  have a := (padT b A d).lift (g:=move F) Input.pad
    (by intro i j e;simp only [move,e])
  have t := (Copy.both (header w d) (suffix w A)).lift (g:=move F) (.merge n)
    (by intro i j e;simp only [move,e])
  have v := erase n F (Pack.mem A d w) (header w d)
  have len : (header w d).length = (n+1+1)*(w+1) := by simp only [header,table_length,
    List.length_cons,Addr.row,List.length_map,List.length_finRange]
  rw [len,← layout] at t
  rw [len] at v
  have z := (Within.fromRun (run h hn hf hs)).lift (g:=move F) Input.run
    (by intro i j e;simp only [move,e,Option.map_some])
  exact (a.trans (.cons rfl ((Within.exactT t).trans (.cons rfl (v.trans z))))).run rfl
theorem optimum (h : LP.Input A b) (hn : ∀ p, 0 ≤ A p)
    (hf : Pack.Responds F L (precision n b (W d)) s)
    (hs : LP.OutputBound (asLP L) (b+2*W d+1) s) (hl : LP.Exact (asLP L)) (hw : 0 < W d) :
    let w := precision n b (W d)
    ∃ D : Pair n,
      (Trace.advance (move F))^[totalTime n b s (W d)] (beginWith n (header w d) (mcode w A)) =
        .run (.done n ((W d)^2*n^2) (Pack.mem A d w)
          (some (Level.encode D,record w (Rank.score A d D)))) ∧
      0 < volN d D.1 ∧ 0 < volN d D.2 ∧
      ∀ C : Pair n, 0 < volN d C.1 → 0 < volN d C.2 →
        |Layers.ratio (matrix A) (costs d) C| ≤ |Layers.ratio (matrix A) (costs d) D| := by
  intro w
  obtain ⟨D,e,x,y,g⟩ := absolute hn (LP.solves hl A d) hw
  refine ⟨D,?_,x,y,g⟩
  rw [machine h hn hf hs,e]
  rfl
end GraphRegularity.Gate.Select
