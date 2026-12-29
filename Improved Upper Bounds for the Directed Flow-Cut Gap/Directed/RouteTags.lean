import Directed.RouteDelete
namespace Directed.Routes
open Finset Potential
variable {V : Type} [Fintype V] [LinearOrder V] {G : V → V → Prop} [DecidableRel G]
    {U : Finset V} {a b : V} {B : ℚ} {f : V × V → ℚ} {R : ℚ} {x : V → ℚ}

open Poly
def expand (T : Finset (Key V)) : Tags (Fintype.card V) :=
  fun i => if h : i.val < Fintype.card ↥T then
    ((Emit.index ↥T).symm ⟨i.val,h⟩).val else 0

omit [LinearOrder V] in
theorem includes {T : Finset (Key V)} (le : T.card ≤ Fintype.card V)
    (j : Key V) (m : j ∈ T) : ∃ i, expand T i = j := by
  let v : ↥T := ⟨j,m⟩
  let i := Emit.index ↥T v
  have t : Fintype.card ↥T ≤ Fintype.card V := by simpa using le
  refine ⟨⟨i.val,i.isLt.trans_le t⟩,?_⟩
  simp only [expand,i,dite_eq_left (Emit.index ↥T v).isLt,Fin.eta,Equiv.symm_apply_apply]
  rfl

variable (G U a b B)
theorem priceable (h : Paths G U a b B x) {T : Finset (Key V)}
    (v : blocks G U a b B T x) (le : T.card ≤ Fintype.card V) :
    ∃ y, Priced G U a b B (Emit.index V) x (expand T) y := by
  let A := Potential.rows G U a b (Emit.index V) (expand T)
  let c := bills G U a b B (Emit.index V) (expand T)
  have z : LP.Dual A Emit.objective (fun _ => 0) := by simp [LP.Dual,Emit.objective]
  obtain ⟨y,_,t,e⟩ := (exact_iff (c:=c) (x:=x) z).mpr
    ⟨(restricted G U a b B _ _ h (Height.input _)).1,by
      intro u p
      refine v u p.1 ?_
      intro i m
      obtain ⟨j,rfl⟩ := includes le i m
      exact p.2 j⟩
  exact ⟨y,t,e⟩

def hints (S : Solver) (p : Plan V) := expand (shrink G U a b B S p).1

theorem immediate {S : Solver} (r : Reliable S) {p : Plan V} (h : Valid G U a b B p) :
    let l := hints G U a b B S p
    scan G U a b B l p h = 0 ∧ firstHit G U a b B l p S r h = 0 := by
  intro l
  obtain ⟨v,k,_⟩ := shrunk G U a b B r h
  have z := (scan_spec G U a b B l h).2.2.mpr (priceable G U a b B h.project v k)
  exact ⟨z,(first_eq ..).trans z⟩
end Directed.Routes
