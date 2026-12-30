import FeasibleInputs
set_option autoImplicit false
namespace Bridge.Clean.Feasibility
open Distance
variable {V : Type} {G D : List (V × V)}

def fixedVertex (D : List (V × V)) (x : V) :=
  ∃ d∈D, x=d.1 ∨ x=d.2

def within (G D : List (V × V)) (S : V → Prop) :=
  ∃ d∈D, ∃ l, Path G d.1 d.2 l ∧ ∀ e∈l, S e.1 ∧ S e.2

theorem vertex : (∃ S : V → Prop, (∀ x, fixedVertex D x → S x) ∧ ¬within G D S) ↔
    ¬within G D (fixedVertex D) := by
  constructor
  · rintro ⟨S,i,h⟩ ⟨d,m,l,p,b⟩
    exact h ⟨d,m,l,p,fun e j => ⟨i _ (b e j).1,i _ (b e j).2⟩⟩
  exact fun h => ⟨_,fun _ i => i,h⟩

def five : List (Nat × Nat) := [(0,1),(1,2),(1,3),(3,4)]
def requests : List (Nat × Nat) := [(0,2),(1,4)]

theorem footnote16 : (∀ d∈requests, d∉five ∧ d.1≠d.2 ∧ ∃ l, Path five d.1 d.2 l) ∧
    ¬∃ S : Nat → Prop, (∀ x, fixedVertex requests x → S x) ∧ ¬within five requests S := by
  constructor
  · intro d i
    simp only [requests,List.mem_cons,List.not_mem_nil,or_false] at i
    rcases i with rfl|rfl
    · exact ⟨by decide,by decide,_,.step (y:=1) (by decide) (.step (by decide) (.nil _))⟩
    exact ⟨by decide,by decide,_,.step (y:=3) (by decide) (.step (by decide) (.nil _))⟩
  rw [vertex]
  intro h
  apply h
  refine ⟨(0,2),by decide,[(0,1),(1,2)],.step (by decide) (.step (by decide) (.nil _)),?_⟩
  have a : fixedVertex requests 0 := ⟨(0,2),by decide,.inl rfl⟩
  have b : fixedVertex requests 1 := ⟨(1,4),by decide,.inl rfl⟩
  have c : fixedVertex requests 2 := ⟨(0,2),by decide,.inr rfl⟩
  intro e i
  simp only [List.mem_cons,List.not_mem_nil,or_false] at i
  rcases i with rfl|rfl
  · exact ⟨a,b⟩
  exact ⟨b,c⟩
end Bridge.Clean.Feasibility
