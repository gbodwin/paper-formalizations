import Init
/-! Lines 34–37, 72–84. A leaf names the physical winner or a draw.
    All internal nodes have at least one move. Turn changes after each edge. -/
namespace Steal.Role

inductive Tree where
| endAt (winner : Option Bool)
| move {n : Nat} (children : Fin (n+1) → Tree)

def Wins (player turn : Bool) : Tree → Prop
| .endAt w => w = some player
| .move f =>
  if player = turn then ∃ i, Wins player (!turn) (f i)
  else ∀ i, Wins player (!turn) (f i)

def DrawFree : Tree → Prop
| .endAt w => w ≠ none
| .move f => ∀ i, DrawFree (f i)

def Decisive (g : Tree) := Wins true true g ∨ Wins false true g

theorem exclusive (g : Tree) (t : Bool) : Wins true t g → ¬ Wins false t g := by
  induction g generalizing t with
  | endAt w => simp [Wins]; grind
  | move f ih =>
    cases t <;> simp only [Wins,Bool.true_eq_false,Bool.false_eq_true,↓reduceIte,Bool.not_true,Bool.not_false]
    · rintro h ⟨i,d⟩; exact ih i _ (h i) d
    · rintro ⟨i,h⟩ d; exact ih i _ h (d i)

theorem determined (g : Tree) (t : Bool) (h : DrawFree g) :
    Wins true t g ∨ Wins false t g := by
  induction g generalizing t with
  | endAt w => rcases w with _|(_|_) <;> simp_all [DrawFree,Wins]
  | move f ih =>
    rw [DrawFree] at h
    cases t <;> simp only [Wins,Bool.true_eq_false,Bool.false_eq_true,↓reduceIte,Bool.not_true,Bool.not_false]
    · apply Classical.or_iff_not_imp_right.mpr
      intro ne i
      exact (ih i _ (h i)).resolve_right (fun a => ne ⟨i,a⟩)
    · apply Classical.or_iff_not_imp_left.mpr
      intro ne i
      exact (ih i _ (h i)).resolve_left (fun a => ne ⟨i,a⟩)

def swap : Tree → Tree
| .endAt w => .endAt (w.map Bool.not)
| .move f => .move (fun i => swap (f i))

theorem swap_wins (g : Tree) (s t : Bool) : Wins (!s) (!t) (swap g) ↔ Wins s t g := by
  induction g generalizing t with
  | endAt w => cases w <;> simp [swap,Wins]
  | move f ih =>
    rw [swap,Wins,Wins]
    simp only [ih]; cases s <;> cases t <;> rfl

/-- True selects P1, false selects P2. On the first branch the opponent
    takes a forced pass so P1 still gets the first move of the original game. -/
def after (g : Tree) (role : Bool) : Tree :=
  if role then .move (n:=0) (fun _ => g) else swap g
def choose (g : Tree) : Tree := .move (n:=1) fun i => after g (i.val == 0)
def Opening (g : Tree) (role : Bool) := Wins true false (after g role)

theorem exact_answer (g : Tree) (role : Bool) : Opening g role ↔ Wins role true g := by
  cases role
  · exact swap_wins g false true
  · change Wins true false (.move (n:=0) (fun _ => g)) ↔ _
    rw [Wins]
    exact ⟨fun h => h 0,fun h _ => h⟩

theorem openings (g : Tree) : Wins true true (choose g) ↔ ∃ r, Opening g r := by
  rw [choose,Wins,ite_eq_left rfl]
  constructor
  · rintro ⟨i,h⟩; exact ⟨_,h⟩
  · rintro ⟨r,h⟩; cases r
    · exact ⟨1,h⟩
    · exact ⟨0,h⟩

theorem sharp (g : Tree) : Wins true true (choose g) ↔ Decisive g := by
  rw [openings]
  constructor
  · rintro ⟨r,h⟩
    cases r
    · exact .inr ((exact_answer _ _).mp h)
    · exact .inl ((exact_answer _ _).mp h)
  · rintro (h|h)
    · exact ⟨true,(exact_answer _ _).mpr h⟩
    · exact ⟨false,(exact_answer _ _).mpr h⟩

theorem decode (g : Tree) (d : Decisive g) (r : Bool) :
    Opening g r ↔ (r = true ↔ Wins true true g) := by
  rw [exact_answer]
  cases r
  · simp only [Bool.false_eq_true,false_iff]
    exact ⟨fun b a => exclusive g true a b,d.resolve_left⟩
  · simp

theorem no_second (g : Tree) : ¬ Wins false true (choose g) := by
  intro w
  rw [choose,Wins,ite_eq_right (by decide)] at w
  have a : Wins false false (.move (n:=0) (fun _ => g)) := w 0
  have b : Wins false false (swap g) := w 1
  rw [Wins,ite_eq_left rfl] at a
  obtain ⟨_,l⟩ := a
  exact exclusive g true ((swap_wins g true true).mp b) l

theorem repair (g : Tree) (h : DrawFree g) :
    Wins true true (choose g) ∧ ∀ r, Opening g r ↔ (r = true ↔ Wins true true g) :=
  ⟨(sharp g).mpr (determined g true h),decode g (determined g true h)⟩

/-- First can take a draw or allow Second a choice between two outright results. -/
def exampleDraw : Tree := .move (n:=1) fun i =>
  if i.val = 0 then .endAt none else .move (n:=1) fun j => .endAt (some (j.val == 0))

theorem obstruction : ¬ Decisive exampleDraw ∧ (∀ r, ¬ Opening exampleDraw r) ∧
    ¬ Wins true true (choose exampleDraw) ∧ ¬ Wins false true (choose exampleDraw) := by
  have d : ¬ Decisive exampleDraw := by
    unfold Decisive exampleDraw
    simp only [Wins,Bool.false_eq_true,↓reduceIte,Bool.not_true]
    rintro (⟨i,h⟩|h)
    · split at h
      · contradiction
      · exact Bool.noConfusion (Option.some.inj (h 1))
    · have impossible : (none : Option Bool) = some false := h 0
      contradiction
  refine ⟨d,?_,fun w => d ((sharp _).mp w),no_second _⟩
  exact fun r h => d ((sharp _).mp ((openings _).mpr ⟨r,h⟩))

def nodes : Tree → Nat
| .endAt _ => 1
| .move (n:=n) f => ((List.finRange (n+1)).map fun i => nodes (f i)).sum + 1

theorem nodes_swap (g : Tree) : nodes (swap g) = nodes g := by
  induction g with
  | endAt => rfl
  | move f ih => simp only [swap,nodes,ih]

theorem nodes_choice (g : Tree) : nodes (choose g) = 2 * nodes g + 2 := by
  change nodes g + 0 + 1 + (nodes (swap g) + 0) + 1 = _
  rw [nodes_swap]; omega
end Steal.Role
