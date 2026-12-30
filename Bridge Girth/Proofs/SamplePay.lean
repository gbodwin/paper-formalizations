import SampleLoad
set_option autoImplicit false
namespace Bridge.Clean.Hop.Packing
open Dye Core
variable {P V X : Type} {s t : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p H k L B T h d M : Nat}

noncomputable def fiber (s : Rows P V) (x : V) := select s (fun z => z.2=x)

structure Ticket (s : Rows P V) (ps : List P) (d M : Nat) (w : V → Nat) : Prop where
  pos : 0<d
  row : ∀ z ∈ s, z.1 ∈ ps
  size : s.length ≤ M
  cap : ∀ r, d * mass s Prod.fst r ≤ M
  localSize : ∀ x, (fiber s x).length ≤ w x
  localCap : ∀ x r, d * mass (fiber s x) Prod.fst r ≤ w x

variable {w : V → Nat}

def good (s : Rows P V) (d M : Nat) (w : V → Nat) (f : P → Nat) (z : P × V) :=
  d*(live s f).length ≤ 8*M ∧ d*(live (fiber s z.2) f).length ≤ 8*w z.2

noncomputable def paid (s : Rows P V) (d M : Nat) (w : V → Nat) (f : P → Nat) :=
  select s (fun z => f z.1=0 ∧ good s d M w f z)

theorem coverage (a : Ticket s ps d M w) (z : P × V) (m : z ∈ s) :
    d^ps.length ≤ 2*d*sumD d ps (fun f => flag (f z.1=0 ∧ good s d M w f z)) := by
  let G := fun f => flag (good s d M w f z)
  have b := loadBound a.row a.pos z.1 a.size (a.cap z.1)
  have c := loadBound (s:=fiber s z.2) (ps:=ps)
    (fun u h => a.row u (sel.mp h).1) a.pos z.1 (a.localSize _) (a.localCap _ _)
  let F := fun f => paint f z.1 0
  have e := sMon d ps (F:=fun _ => 1) (G:=fun f =>
    G (F f) + flag (8*M < d*(live s (F f)).length) +
      flag (8*w z.2 < d*(live (fiber s z.2) (F f)).length))
    (by intro f; unfold G good flag; split <;> split <;> split <;> omega)
  rw [sConst,Nat.mul_one,sumAdd,sumAdd] at e
  have l := condition (a.row _ m) (List.mem_range.mpr a.pos) G
  have eq : (fun f => flag (f z.1=0 ∧ good s d M w f z)) =
      fun f => flag (f z.1=0)*G f := by
    funext f; unfold G flag; split <;> split <;> split <;> simp_all
  rw [eq,Nat.mul_assoc,← l]
  unfold F at e
  omega

theorem sampled (a : Ticket s ps d M w) :
    d^ps.length * s.length ≤ 2*d*sumD d ps (fun f => (paid s d M w f).length) := by
  have e := mon (s:=s) (coverage a)
  rw [Dye.const,scale,← sSwap,Nat.mul_comm] at e
  simp only [flags] at e
  exact e

end Bridge.Clean.Hop.Packing
