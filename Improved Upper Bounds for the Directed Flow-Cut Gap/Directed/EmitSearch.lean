import Directed.EmitPack
namespace Directed.Emit
open Poly Maker Height Finset
variable {I J : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]
    {A : I → J → ℚ} {b : I → ℚ} {d x : J → ℚ} {y : I → ℚ} {e : ℕ}

def matchesAt (A : I → J → ℚ) (b : I → ℚ) (d z : J → ℚ) (s : ℕ) :=
  (Rational.vectors I s).filter (fun v =>
    (Poly.supp v).card ≤ Fintype.card J ∧ LP.Dual A d v ∧ dot d z = dot b v)

structure Target (A : I → J → ℚ) (b : I → ℚ) (d z : J → ℚ) (e : ℕ) : Prop where
  feasible : LP.Primal A b z
  small : ∀ j, Small (e+1) (z j)
  endGrid : (matchesAt A b d z (2^e)).Nonempty

theorem target (hx : LP.Primal A b x) (hy : LP.Dual A d y)
    (ha : ∀ i j, UnitEntry (A i j)) (hb : ∀ i, Small e (b i)) (hd : ∀ j, Small e (d j)) :
    Target A b d (Maker.solve A b d x y) (radius (Fintype.card J+1) e) := by
  obtain ⟨p,s,v,q,eq,c,k⟩ := solved hx hy ha hb hd
  exact ⟨p,s,v,mem_filter.mpr ⟨Fintype.mem_piFinset.mpr c.grid,k,q,eq⟩⟩

variable {z : J → ℚ}

omit [LinearOrder J] in
theorem Target.stops (h : Target A b d z e) : ∃ s, (matchesAt A b d z s).Nonempty :=
  ⟨_,h.endGrid⟩

def locate (h : Target A b d z e) := Nat.find h.stops
def recover (h : Target A b d z e) : I → ℚ :=
  select (matchesAt A b d z (locate h)) (Nat.find_spec h.stops)

omit [LinearOrder J] in
theorem recover_spec (h : Target A b d z e) :
    let v := recover h
    locate h ≤ 2^e ∧ (Poly.supp v).card ≤ Fintype.card J ∧ LP.Dual A d v ∧
      dot d z = dot b v ∧ (∀ i, Small (e+1) (v i)) := by
  intro v
  have le : locate h ≤ 2^e := Nat.find_min' h.stops h.endGrid
  have m : v ∈ matchesAt A b d z (locate h) := selected _ _
  obtain ⟨inV,sz,du,eq⟩ := mem_filter.mp m
  exact ⟨le,sz,du,eq,fun i => grid_small (Fintype.mem_piFinset.mp inV i) le⟩

def generate (l : I ↪ Word (Fintype.card J+1)) (h : Target A b d z e) :=
  pack l e z (recover h)

omit [LinearOrder J] in
theorem generate_spec (l : I ↪ Word (Fintype.card J+1)) (h : Target A b d z e) :
    let p := generate l h
    Poly.check A b d l p = true ∧ readX p = z ∧ readY l p.2 = recover h ∧
      (Poly.supp (readY l p.2)).card ≤ Fintype.card J := by
  intro p
  obtain ⟨_,s,u,eq,k⟩ := recover_spec h
  obtain ⟨ex,ey⟩ := pack_spec l h.small k h.feasible.1 u.1 s
  change readX p = z at ex
  change readY l p.2 = recover h at ey
  refine ⟨?_,ex,ey,by rwa [ey]⟩
  simp only [Poly.check,decide_eq_true_eq,ex,ey]
  exact ⟨h.feasible,u,eq⟩
end Directed.Emit
