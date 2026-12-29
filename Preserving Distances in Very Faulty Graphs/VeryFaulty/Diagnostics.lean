import VeryFaulty.Rates
import VeryFaulty.Probability
import VeryFaulty.WeightedUpper

namespace VeryFaulty.Diagnostics
open Finset

namespace Ownership
open VeryFaulty.Unit
abbrev V := Fin 7
def K : Edges V := {(0,2),(1,2),(2,3),(3,4),(2,5),(5,6),(6,4)}
def X (i : Bool) : V := if i then 1 else 0
def block (i : Bool) : Edges V := if i then {(2,3)} else {(3,4)}
def p (x : V) : ℕ := match x.val with | 2 => 1 | 3 | 5 => 2 | 4 | 6 => 3 | _ => 0
def q (i : Bool) (x : V) : ℕ := if x = 4 then 4 else if i ∧ x = 3 then 3 else p x

theorem feasible : Feasible K one p := by
  unfold Feasible
  decide

theorem loss (i : Bool) : Feasible (K \ block i) one (q i) := by
  cases i <;> unfold Feasible <;> decide

theorem original (i : Bool) : Walk K one (X i) 4 3 := by
  have a : (X i,2) ∈ K := by cases i <;> decide
  have b : ((2,3) : V × V) ∈ K := by decide
  have c : ((3,4) : V × V) ∈ K := by decide
  exact ((Walk.forward .nil a).forward b).forward c

theorem alt (i : Bool) : Walk (K \ block i) one (X i) 4 4 := by
  have a : (X i,2) ∈ K \ block i := by cases i <;> decide
  have b : ((2,5) : V × V) ∈ K \ block i := by cases i <;> decide
  have c : ((5,6) : V × V) ∈ K \ block i := by cases i <;> decide
  have e : ((6,4) : V × V) ∈ K \ block i := by cases i <;> decide
  exact (((Walk.forward .nil a).forward b).forward c).forward e

theorem far (i j : Bool) : Far (K \ block i) (X j) 4 4 := by
  intro a r
  have := potential (loss i) r
  have h4 : q i 4 = 4 := by cases i <;> decide
  have h0 : q i (X j) = 0 := by cases i <;> cases j <;> decide
  omega

/-- The two distinct distance-three pairs own disjoint blocks. Each individual
deletion raises its designated distance by one. Deleting only the other
block ALSO raises the retained demand's distance by one. -/
theorem counterexample :
    Disjoint (block true) (block false) ∧ X true ≠ X false ∧
    ∀ i, Walk K one (X i) 4 3 ∧ Far K (X i) 4 3 ∧
      Walk (K \ block i) one (X i) 4 4 ∧ Far (K \ block i) (X i) 4 4 ∧
      Far (K \ block (!i)) (X i) 4 4 := by
  refine ⟨by decide,by decide,fun i => ⟨original i,?_,alt i,far i i,far (!i) i⟩⟩
  intro a r
  have := potential feasible r
  have h4 : p 4 = 3 := by decide
  have h0 : p (X i) = 0 := by cases i <;> decide
  omega
end Ownership

namespace Diamond
open Source
abbrev V := Fin 4
def R (x y : V) := (x = 0 ∧ (y = 1 ∨ y = 2)) ∨ ((x = 1 ∨ x = 2) ∧ y = 3)
def F : Edges V := {(1,1)}
def short : Finset V := {0,1,3}
def next (x y : V) := R x y ∧ y ∉ short

theorem incoming (x : V) : ¬next x 3 := by simp [next,short]

theorem survives : Path (alive R false F) 0 3 2 := by
  apply Path.step (y := 2)
  · simp [alive,hit,F,R]
  · apply Path.step (y := 3) _ (.nil _)
    simp [alive,hit,F,R]

theorem last (H : Edges V) (h : ∀ x, (x,3) ∈ H → x = 1 ∨ next x 3) (s : V) (d : ℕ)
    (p : Path (alive (arcs false H) false F) s 3 d) : s = 3 := by
  induction d generalizing s with
  | zero => cases p; rfl
  | succ d ih =>
    cases p with
    | @step x y _ _ e q =>
      obtain rfl := ih y q
      have h₁ := (h s (e.1.resolve_right (by simp))).resolve_right (incoming _)
      subst s
      exact (e.2 _ (mem_singleton_self _) (.inl ⟨rfl,.inl rfl⟩)).elim

/-- For target 3, if the first path was 0-1-3 and later rounds
delete all incoming edges at short vertices, no such output works. -/
theorem counterexample (H : Edges V) (h : ∀ x, (x,3) ∈ H → x = 1 ∨ next x 3) :
    ¬Sourcewise R false {0} 1 H := by
  intro sw
  obtain ⟨a,_,q⟩ := shortest survives
  have eq := last H h _ _ (sw.2 (mem_singleton_self _) F (by decide) q)
  contradiction
end Diamond

namespace Zero
open Weighted
abbrev V := Fin 4
def G : U V := {s(0,1),s(1,3),s(0,2),s(3,2),s(2,1)}
def fault : Sym2 V := s(2,1)
def replacement : Edges V := {(0,1),(1,3)}
noncomputable def w : Sym2 V → ℝ := fun _ => 0

def optimal (H : U V) (s t : V) (a : D) : Prop :=
  Route edge H w s t a ∧ ∀ ⦃b⦄, Route edge H w s t b → (ofLex a).1 ≤ (ofLex b).1

theorem zero_opt {H : U V} {s t : V} {a : D} (p : Route edge H w s t a)
    (ha : (ofLex a).1 = 0) : optimal H s t a :=
  ⟨p,fun _ q => ha.le.trans (project (q.nonneg fun _ _ => le_rfl))⟩

def through (s x : V) : Prop :=
  ∃ y : V, edge y x = fault ∧ s ≠ y ∧ y ≠ x ∧ x ≠ s ∧
    edge s y ∈ G ∧ edge y x ∈ G ∧ optimal G s x (0+len (w (edge s y))+len (w (edge y x)))

theorem uses (s : V) (hs : s = 0 ∨ s = 3) : through s 1 := by
  have he : edge s 2 ∈ G := by rcases hs with rfl|rfl <;> decide
  have hf : edge 2 1 ∈ G := by decide
  refine ⟨2,rfl,by rcases hs with rfl|rfl <;> decide,by decide,by rcases hs with rfl|rfl <;> decide,he,hf,zero_opt ((Route.step .nil he).step hf) ?_⟩
  change (0 : ℝ)+0+0 = 0
  simp

/-- Zero costs and the literal quantifier over *all* real-weight shortest
paths. Each of the two edges of the indicated simple replacement path
fails a side condition. No assertion about fixed lexicographic ties. -/
theorem counterexample :
    replacement = {((0 : V),1),(1,3)} ∧
    optimal (G.erase fault) 0 3 (0+len 0+len 0) ∧
    ∀ z ∈ replacement, through 0 z.1 ∨ through 3 z.2 := by
  have ha : edge 0 1 ∈ G.erase fault := by decide
  have hb : edge 1 3 ∈ G.erase fault := by decide
  refine ⟨rfl,zero_opt ((Route.step .nil ha).step hb) ?_,?_⟩
  · change (0 : ℝ)+0+0 = 0; simp
  intro z hz
  simp [replacement] at hz
  rcases hz with rfl|rfl
  · exact .inr (uses 3 (.inr rfl))
  · exact .inl (uses 0 (.inl rfl))
end Zero
end VeryFaulty.Diagnostics
