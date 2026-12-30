import Matching51
set_option autoImplicit false
namespace Bridge.Clean.Feasibility
open Std Lean.Grind Distance
variable {V R : Type} {G H D : List (V × V)} {x y : V}

def separate (H : List (V × V)) (x y : V) := ∀ l, ¬Path H x y l

theorem separates : separate [] x y ↔ x≠y := by
  constructor
  · rintro h rfl
    exact h [] (.nil _)
  intro n l p
  cases p with
  | nil => exact n rfl
  | step m _ => cases m

theorem multicut : (∃ H ⊆ G, ∀ d∈D, separate H d.1 d.2) ↔ ∀ d∈D, d.1≠d.2 := by
  constructor
  · rintro ⟨_,_,s⟩ ⟨x,y⟩ i e
    change x=y at e
    subst y
    exact s _ i [] (.nil _)
  intro h
  exact ⟨[],List.nil_subset _,fun _ i => separates.mpr (h _ i)⟩

theorem sparse : (∃ H ⊆ G, ∃ d∈D, separate H d.1 d.2) ↔ ∃ d∈D, d.1≠d.2 := by
  constructor
  · rintro ⟨_,_,⟨x,y⟩,i,s⟩
    refine ⟨_,i,?_⟩
    change x≠y
    rintro rfl
    exact s [] (.nil _)
  rintro ⟨d,i,h⟩
  exact ⟨[],List.nil_subset _,_,i,separates.mpr h⟩

theorem steiner : (∃ H ⊆ G, ∀ d∈D, ∃ l, Path H d.1 d.2 l) ↔
    ∀ d∈D, ∃ l, Path G d.1 d.2 l := by
  constructor
  · rintro ⟨_,s,h⟩ d i
    obtain ⟨l,t⟩ := h d i
    exact ⟨l,t.change (fun _ m => s (t.subset m))⟩
  exact fun h => ⟨G,List.Subset.refl _,h⟩

variable [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
  {a : R} {f : V × V → R}

attribute [local instance] Semiring.natCast Ring.intCast
def shortest (G : List (V × V)) (f : V × V → R) (x y : V) (b : R) :=
  (∃ l, Path G x y l ∧ LP.amount f l=b) ∧ ∀ l, Path G x y l → b≤LP.amount f l

def stretch (G D H : List (V × V)) (f : V × V → R) (a : R) :=
  ∀ d∈D, ∀ b, shortest G f d.1 d.2 b → ∃ c, shortest H f d.1 d.2 c ∧ c≤a*b

theorem possible (ha : 1≤a) : (∃ H ⊆ G, stretch G D H f a) ↔
    ∀ d∈D, ∀ b, shortest G f d.1 d.2 b → a=1 ∨ 0≤b := by
  constructor
  · rintro ⟨_,s,h⟩ d i b m
    obtain ⟨c,⟨⟨l,t,rfl⟩,_⟩,u⟩ := h d i b m
    have := m.2 l (t.change (fun _ j => s (t.subset j)))
    by_cases neg : b<0
    · have z := (Field.IsOrdered.mul_lt_mul_iff_of_neg_right (a:=a) (b:=1) neg)
      grind
    grind
  intro h
  refine ⟨G,List.Subset.refl _,fun d i b z => ⟨b,z,?_⟩⟩
  rcases h d i b z with e|e
  · rw [e,Semiring.one_mul];exact Std.IsPreorder.le_refl _
  have := OrderedRing.mul_le_mul_of_nonneg_right ha e
  grind
theorem singleArc (ha : 1<a) :
    ¬∃ H ⊆ [(false,true)], stretch [(false,true)] [(false,true)] H (fun _ => (-1:R)) a := by
  intro s
  have m : shortest [(false,true)] (fun _ => (-1:R)) false true (-1) := by
    constructor
    · exact ⟨_,.step (.head _) (.nil _),by rw [LP.amount,LP.amount];grind⟩
    intro l i
    cases i with
    | step g w =>
      cases List.mem_singleton.mp g
      cases w with
      | nil => rw [LP.amount,LP.amount];grind
      | step j _ => cases List.mem_singleton.mp j
  have k := (possible (by grind : 1≤a)).mp s _ (.head _) (-1) m
  grind
end Bridge.Clean.Feasibility
