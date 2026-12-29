import HandoffSlot
namespace DynamicSpanners.Regroup.Link
open Finset
variable {V : Type*} [LinearOrder V]

def repair (K : ℕ) (f : ℕ → V) (X Y : Finset V) (x : V) : (ℕ → V) × List (Move V) :=
  if X=Y then (f,[])
  else if x ∈ X then
    let i := locate f X.card x
    (pull f i X.card,takeOut K f (X.card-1) i)
  else (Function.update f X.card x,[(X.card/K,x)])

theorem repair_ok {K : ℕ} (kp : 0 < K) {f : ℕ → V} {X Y : Finset V} {x : V}
    (ok : Exact f X) (step : ∀ v, v ≠ x → (v ∈ X ↔ v ∈ Y)) :
    let z := repair K f X Y x
    Exact z.1 Y ∧ z.2.length ≤ 3 ∧ Safe K (load K f X.card) z.2 ∧
      z.2.foldl run (load K f X.card) = load K z.1 Y.card := by
  dsimp only [repair]
  split
  next h => subst Y; exact ⟨ok,by simp,trivial,rfl⟩
  next ne =>
    split
    next m =>
      have same : Y = X.erase x := by ext; simp; grind
      obtain ⟨lt,eq⟩ := found ok m
      have a := pop ok lt
      have sz : X.card=X.card-1+1 := by omega
      have b := remove_ok ok sz lt kp
      rw [←sz] at b
      rw [same,card_erase_of_mem m]
      rw [eq] at a
      refine ⟨a,?_,b⟩
      dsimp only [takeOut]
      split <;> simp
    next n =>
      have same : Y = insert x X := by ext; simp; grind
      have e : run (load K f X.card) (X.card/K,x) =
          load K (Function.update f X.card x) (X.card+1) := by
        have z : x ∉ blockAt K f X.card (X.card/K) := by
          intro h
          obtain ⟨i,m,rfl⟩ := mem_image.mp h
          exact n (ok.1 i (mem_range.mp (mem_filter.mp m).1))
        funext j
        by_cases h : j = X.card/K
        · subst j; simp [run,load,appendAtom,flip,z]
        · simp [run,load,h,Ne.symm h,appendAtom]
      rw [same,card_insert_of_notMem n]
      refine ⟨push ok n,by simp,?_,e⟩
      dsimp only
      rw [Safe,e]
      exact ⟨bounded kp ..,bounded kp ..,trivial⟩

structure Scene (V : Type*) where
  graph : Graph V
  cells : V → Slots V

inductive Op (V : Type*)
  | arc (e : V × V)
  | cell (u : V) (p : Move V)
  | idle (e : V × V)

def Op.tag : Op V → V × V
  | .arc e | .idle e => e
  | .cell u p => (u,p.2)

def act (g : Scene V) : Op V → Scene V
  | .arc e => {g with graph := flip g.graph e}
  | .cell u p => {g with cells := Function.update g.cells u (run (g.cells u) p)}
  | .idle _ => g

def legal (K : ℕ) (g : Scene V) : Op V → Prop
  | .cell u p => (g.cells u p.1).card ≤ K ∧ (run (g.cells u) p p.1).card ≤ K
  | _ => True

def Trace (K : ℕ) (g : Scene V) : List (Op V) → Prop
  | [] => True
  | z::zs => legal K g z ∧ Trace K (act g z) zs

theorem trace_cat (K : ℕ) (g : Scene V) (l r : List (Op V)) :
    Trace K g (l++r) ↔ Trace K g l ∧ Trace K (l.foldl act g) r := by
  induction l generalizing g with
  | nil => simp [Trace]
  | cons z zs ih => simp only [List.cons_append,Trace,List.foldl_cons,ih,and_assoc]

theorem line (g : Scene V) (u : V) (K : ℕ) (ps : List (Move V))
    (h : Safe K (g.cells u) ps) :
    Trace K g (ps.map (Op.cell u)) ∧
    (ps.map (Op.cell u)).foldl act g =
      {g with cells := Function.update g.cells u (ps.foldl run (g.cells u))} := by
  induction ps generalizing g with
  | nil => simp [Trace]
  | cons p ps ih =>
    obtain ⟨a,b,c⟩ := (show _ ∧ _ ∧ _ from (Safe.eq_2 ..).mp h)
    have e := ih (act g (.cell u p)) (by simpa [act] using c)
    refine ⟨⟨⟨a,b⟩,e.1⟩,?_⟩
    simp only [List.map_cons,List.foldl_cons,e.2]
    simp [act]

end DynamicSpanners.Regroup.Link
