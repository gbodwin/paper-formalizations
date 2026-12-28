import RestorableShortestPaths.CoreAnswers

/-!
# Layered shortest paths with additive tie weights

The algorithm uses vertex-addressed RAM rows and linked lists. A new
route is a single cons onto a shared reversed prefix. A layer is fully
relaxed before propagating to the next layer. Its work is proportional to
the number of visited vertices and scanned outgoing arcs. The array update
is written extensionally. No path is copied when extending a label.
-/

namespace RestorableShortestPaths.BFS

universe u

structure Entry (V : Type u) where
  depth : Nat
  weight : Int
  back : Route V
  deriving Repr, DecidableEq

abbrev Table (V : Type u) := V → Option (Entry V)
abbrev Batch (V : Type u) := List (V × Entry V)
abbrev Network (V : Type u) := V → List (V × Int)

structure State (V : Type u) where
  table : Table V
  frontier : List V

variable {V : Type u} {G : Graph V} {w : Arc V → Int} {π : Scheme V}
  {s t x y : V} {p : Route V} {M : Table V} {A : Batch V} {e a : Entry V}

def code (w : Arc V → Int) (p : Route V) : Entry V :=
  ⟨p.length,cost w p,p.reverse⟩

def extend (e : Entry V) (x y : V) (d : Int) : Entry V :=
  ⟨e.depth+1,e.weight+d,(x,y)::e.back⟩

theorem extend_code (w : Arc V → Int) (p : Route V) (x y : V) :
    extend (code w p) x y (w (x,y)) = code w (p ++ [(x,y)]) := by
  simp [extend,code]

def choose (prev : Option (Entry V)) (a : Entry V) : Entry V :=
  match prev with
  | none => a
  | some b => if a.weight < b.weight then a else b

theorem choose_from (prev : Option (Entry V)) (a : Entry V) :
    choose prev a = a ∨ prev = some (choose prev a) := by
  cases prev <;> simp only [choose,reduceCtorEq,Option.some.injEq,or_false]
  split <;> simp

theorem choose_le (prev : Option (Entry V)) (a : Entry V) :
    (choose prev a).weight ≤ a.weight := by
  cases prev <;> simp [choose]
  split <;> omega

theorem choose_old (b a : Entry V) : (choose (some b) a).weight ≤ b.weight := by
  simp only [choose]
  split <;> omega

variable [DecidableEq V]

def load (old : Table V) : Batch V → State V
  | [] => ⟨old,[]⟩
  | (x,a) :: as =>
    let r := load old as
    let prev := r.table x
    let best := choose prev a
    ⟨Function.update r.table x (some best),
     if prev.isNone then x :: r.frontier else r.frontier⟩

theorem load_from (h : (load M A).table x = some e) :
    M x = some e ∨ (x,e) ∈ A := by
  induction A with
  | nil => exact Or.inl h
  | cons b A ih =>
    obtain ⟨y,a⟩ := b
    by_cases he : x = y
    · subst y
      simp only [load,Function.update_self,Option.some.injEq] at h
      subst e
      rcases choose_from ((load M A).table x) a with hnew | hold
      · exact Or.inr (by rw [hnew]; exact List.mem_cons_self)
      · exact (ih hold).imp id (List.mem_cons_of_mem _)
    · simp only [load,Function.update_of_ne he] at h
      exact (ih h).imp id (List.mem_cons_of_mem _)

theorem load_min (h : M x = some e ∨ (x,e) ∈ A) :
    ∃ b, (load M A).table x = some b ∧ b.weight ≤ e.weight := by
  induction A with
  | nil =>
    have hh : M x = some e := h.resolve_right List.not_mem_nil
    exact ⟨e,hh,Int.le_refl _⟩
  | cons b A ih =>
    obtain ⟨y,a⟩ := b
    by_cases he : (x,e) = (y,a)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact ⟨choose ((load M A).table x) e,by simp only [load,Function.update_self],choose_le _ _⟩
    have h' : M x = some e ∨ (x,e) ∈ A :=
      h.imp id (fun h => (List.mem_cons.mp h).resolve_left he)
    obtain ⟨c,hc,hc'⟩ := ih h'
    by_cases hxy : x = y
    · subst y
      refine ⟨choose (some c) a,?_,(choose_old c a).trans hc'⟩
      simp only [load,Function.update_self,hc]
    · exact ⟨c,by simp only [load,Function.update_of_ne hxy,hc],hc'⟩

theorem load_frontier (M : Table V) (A : Batch V) (x : V) :
    x ∈ (load M A).frontier ↔ M x = none ∧ (load M A).table x ≠ none := by
  induction A with
  | nil => simp [load]
  | cons b A ih =>
    obtain ⟨y,a⟩ := b
    by_cases he : x = y
    · subst y
      simp only [load,Function.update_self,ne_eq,reduceCtorEq,not_false_eq_true,and_true]
      cases hprev : (load M A).table x with
      | none =>
        have hm : M x = none := by
          cases hx : M x with
          | none => rfl
          | some c =>
            obtain ⟨d,hd,_⟩ := load_min (A := A) (Or.inl hx)
            rw [hprev] at hd
            contradiction
        simp [hm]
      | some c =>
        simp only [hprev,ne_eq,reduceCtorEq,not_false_eq_true,and_true] at ih
        exact ih
    · simp only [load,Function.update_of_ne he]
      split <;> simp [he,ih]

theorem load_nodup (M : Table V) (A : Batch V) : (load M A).frontier.Nodup := by
  induction A with
  | nil => exact List.nodup_nil
  | cons b A ih =>
    obtain ⟨x,a⟩ := b
    simp only [load]
    split
    · rename_i h
      have hnone := Option.isNone_iff_eq_none.mp h
      exact List.nodup_cons.mpr ⟨fun hx => ((load_frontier _ _ _).mp hx).2 hnone,ih⟩
    · exact ih

def initial (s : V) : State V :=
  ⟨fun x => if x = s then some ⟨0,0,[]⟩ else none,[s]⟩

def arcs (net : Network V) (st : State V) (x : V) : Batch V :=
  match st.table x with
  | none => []
  | some e => (net x).map (fun z => (z.1,extend e x z.1 z.2))

def expand (net : Network V) (st : State V) : Batch V :=
  st.frontier.flatMap (arcs net st)

def step (net : Network V) (st : State V) : State V := load st.table (expand net st)

def run (net : Network V) (s : V) : Nat → State V
  | 0 => initial s
  | n+1 => step net (run net s n)

/-- The supplied adjacency records carry the directed weights at both ends.
Their order is irrelevant. -/
def Represents (G : Graph V) (w : Arc V → Int) (net : Network V) : Prop :=
  ∀ x y d, (y,d) ∈ net x ↔ G.adj x y ∧ d = w (x,y)

structure Invariant (G : Graph V) (w : Arc V → Int) (π : Scheme V)
    (s : V) (n : Nat) (st : State V) : Prop where
  sound : ∀ {x e}, st.table x = some e →
    ∃ p, Walk G s x p ∧ p.length ≤ n ∧ e = code w p
  reached : ∀ {x}, Reach G s x → (π s x).length ≤ n → st.table x = some (code w (π s x))
  layer : ∀ x, x ∈ st.frontier ↔ Reach G s x ∧ (π s x).length = n
  nodup : st.frontier.Nodup

end RestorableShortestPaths.BFS
