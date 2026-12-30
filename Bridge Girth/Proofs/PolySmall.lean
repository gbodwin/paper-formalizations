import PolyBound
set_option autoImplicit false
namespace Bridge.Clean.Quadratic.Binary
def f : Poly 2 := (0,0,0)
def g : Poly 2 := (1,1,0)
def first : Poly 2 := (1,0,0)
def last : Poly 2 := (0,1,0)
def first' : Poly 2 := (1,0,1)
def last' : Poly 2 := (0,1,1)

theorem twoCuts :
    [first,f,g,last].map (fun p => eval p 0) = [0,0,0,0] ∧
    [first',f,g,last'].map (fun p => eval p 1) = [0,0,0,0] ∧
    [first,f,g,last].map (fun p => slope p 0) = [0,0,1,1] ∧
    [first',f,g,last'].map (fun p => slope p 1) = [0,0,1,1] ∧
    [first,f,g,last].Nodup ∧ [first',f,g,last'].Nodup ∧
    third 0 f ≠ third 0 g ∧ third 1 f ≠ third 1 g := by decide

abbrev bad (i : Nat) (u v : Poly 2) := i≤1 ∧ u=f ∧ v=g

theorem bridge : ¬Free bad (· < ·) 2 := by
  intro h
  apply h (r:=1) (m:=1) (v:=fun i => if i=0 then f else g)
    (e:=fun _ => 0) (by decide)
  refine ⟨⟨by decide,by decide,?_,fun _ _ => by decide,fun _ _ => by decide⟩,?_,?_⟩
  · intro i a; rw [show i=0 by omega];decide
  · intro i j a b e
    have z : f≠g := by decide
    split at e <;> split at e <;> first | omega | contradiction | exact False.elim (z e.symm)
  intro i j a b _;omega
end Bridge.Clean.Quadratic.Binary
