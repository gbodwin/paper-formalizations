import PackRhs
namespace GraphRegularity.Gate.Pack
open Addr Machine PositiveSelector NotesBridge SelectorRun Cost
variable {n b w k l : ℕ} {A : QMat n} {d : Fin n → ℕ} {r : Bank} {a c : Cmd}
open LP
def flatten (x : Dense) := x.1.flatMap (fun r => r.1 ++ [r.2]) ++ x.2
def dense (A : QMat n) (d : Fin n → ℕ) (g : Guess n) :=
  (SelectorRun.encode (program A d g) (coordinates n) (constraints n)).1
def payload (w : ℕ) (A : QMat n) (d : Fin n → ℕ) (g : Guess n) :=
  table w (flatten (dense A d g))
theorem ordering (n : ℕ) :
    constraints n = fixed n ++ (roots n true ++ roots n false) := by
  simp only [constraints,fixed,roots,boxRows,pairRows,product,List.flatMap_cons,List.flatMap_nil,
    List.map_append,List.map_map,List.map_nil,List.map_cons,List.append_nil,List.append_assoc,
    Function.comp_def,List.map_flatMap,List.cons_append]
theorem layout (A : QMat n) (d : Fin n → ℕ) (g : Guess n) :
    flatten (dense A d g) =
      (fixed n).flatMap (line d g) ++ ((roots n true).flatMap (line d g) ++
        ((roots n false).flatMap (line d g) ++ (coordinates n).map (obj A))) := by
  unfold line
  simp only [flatten,dense,SelectorRun.encode,rows_eq,emit_eq,program,ordering,
    List.flatMap_map,List.flatMap_append,List.append_assoc,WS.cell_eq]

inductive State where
  | goal (i j a b : ℕ) (u : S)
  | right (i a : ℕ) (u : S)
  | left (j b : ℕ) (u : S)
  | fixed (i j a b : ℕ) (u : S)
  | done (n i j a b : ℕ) (m : Store) (t : Grid) (p : Store)
def step : State → Option State
  | .goal i j x y u =>
    match Addr.step u with
    | some v => some (.goal i j x y v)
    | none => match u with
      | .go [] t e [] => some (.right i x (.go [law false] (bank (t .size) j y) e []))
      | _ => none
  | .right i x u =>
    match Addr.step u with
    | some v => some (.right i x v)
    | none => match u with
      | .go [] t e [] => some (.left (t .p) (t .q) (.go [law true] (bank (t .size) i x) e []))
      | _ => none
  | .left j y u =>
    match Addr.step u with
    | some v => some (.left j y v)
    | none => match u with
      | .go [] t e [] => some (.fixed (t .p) j (t .q) y (.go [inequalities] (fresh (t .size)) e []))
      | _ => none
  | .fixed i j x y u =>
    match Addr.step u with
    | some v => some (.fixed i j x y v)
    | none => match u with
      | .go [] t e [] => some (.done (t .size) i j x y e.mem e.grid e.out)
      | _ => none
  | _ => none
def start (n i j x y : ℕ) (m : Store) (t : Grid) :=
  State.goal i j x y (.go [goal] (fresh n) ⟨m,t,[]⟩ [])
def cost (n b : ℕ) :=
  length n b+(lawTime n b+(lawTime n b+(fixedTime n b+1+1)+1)+1)
theorem machine {g : Guess n} (ha : LP.Input A b) (hg : g ∈ requests d) :
    let w := Wd n (b+W d)
    let m := mem A d w
    Within step (cost n (b+W d)) (start n g.i.val g.j.val g.a g.b m (grid n))
      (.done n g.i.val g.j.val g.a g.b m (grid n) (payload w A d g)) := by
  intro w m
  have h : LP.Input A (b+W d) := fun p => (ha p).mono (Nat.le_add_right _ _)
  have e := Nat.le_add_left (W d) b
  have q := requested hg
  let t := table w ((coordinates n).map (obj A))
  let y := table w ((roots n false).flatMap (line d g)) ++ t
  let x := table w ((roots n true).flatMap (line d g)) ++ y
  have s := ((goalT (d:=d) (loopReady n) h) [] []).lift (g:=step) (.goal g.i.val g.j.val g.a g.b)
    (by intro i j u; simp only [step,u])
  rw [List.append_nil] at s
  have r := ((lawT (A:=A) g false e (q.2.trans e)) t []).lift (g:=step) (.right g.i.val g.a)
    (by intro i j u; simp only [step,u])
  have l := ((lawT (A:=A) g true e (q.1.trans e)) y []).lift (g:=step) (.left g.j.val g.b)
    (by intro i j u; simp only [step,u])
  have p := ((fixedT (A:=A) (d:=d) (b:=b+W d) g) x []).lift (g:=step)
    (.fixed g.i.val g.j.val g.a g.b) (by intro i j u; simp only [step,u])
  rw [payload,layout]
  simp only [table,List.flatMap_append]
  exact s.trans (.cons rfl (r.trans (.cons rfl (l.trans (.cons rfl (p.trans (.one rfl)))))))
end GraphRegularity.Gate.Pack
