import ProductDual
import Init.Grind.Ordered.Field
set_option autoImplicit false
namespace Bridge.Clean.LP
open Std Lean.Grind
open OrderedRing
attribute [local instance] Semiring.natCast Ring.intCast
open scoped Classical
variable {R X : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
    {a b B : R} {xs : List X} {x : X}

def Q (v : R) := ∃ i j : Int, (j : R) ≠ 0 ∧ v*j=i

theorem Q.ofInt (i : Int) : Q (i : R) := by
  exact ⟨i,1,by grind,by grind⟩

theorem Q.zero : Q (0 : R) := by exact ⟨0,1,by grind,by grind⟩
theorem Q.one : Q (1 : R) := by exact ⟨1,1,by grind,by grind⟩

theorem Q.add (h : Q a) (j : Q b) : Q (a+b) := by
  obtain ⟨i,k,u,v⟩ := h
  obtain ⟨l,m,s,t⟩ := j
  exact ⟨i*m+l*k,k*m,by grind,by grind⟩

theorem Q.mul (h : Q a) (j : Q b) : Q (a*b) := by
  obtain ⟨i,k,u,v⟩ := h
  obtain ⟨l,m,s,t⟩ := j
  exact ⟨i*l,k*m,by grind,by grind⟩

theorem Q.neg (h : Q a) : Q (-a) := by
  obtain ⟨i,k,u,v⟩ := h
  exact ⟨-i,k,u,by grind⟩

theorem Q.inv (h : Q a) (ne : a≠0) : Q a⁻¹ := by
  obtain ⟨i,k,u,v⟩ := h
  exact ⟨k,i,by grind,by grind⟩
end Bridge.Clean.LP
