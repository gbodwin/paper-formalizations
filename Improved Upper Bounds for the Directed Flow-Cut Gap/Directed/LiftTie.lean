import Directed.LiftServe
namespace Directed.Potential
open Finset Poly Height
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    (U : Finset V) (a b : V) (B L : ℚ) (u : V → ℚ)

def old := Maker.best (rowSet G U a b) U B u

theorem old_spec (h : Paths G U a b B (Maker.seed U u))
    (m : Small (coeffBits (Fintype.card V) L) (4*B)) :
    let z := old G U a b B u
    Paths G U a b B z ∧ (∀ i, Small (power (Fintype.card V) L+1) (z i)) ∧
      ∀ t, Paths G U a b B t → dot Emit.objective t ≤ dot Emit.objective z := by
  let R := rowSet G U a b
  have q := matrix_bound R m
  obtain ⟨p,s,y,v,e,_⟩ := solved h (Emit.zeroDual R) (entries R) q.rhs q.cost
  exact ⟨p,s,fun _ t => (LP.weak t v).trans_eq e.symm⟩

theorem old_plan (h : Paths G U a b B (Maker.seed U u))
    (m : Small (coeffBits (Fintype.card V) L) (4*B)) :
    ∃ p, Valid G U a b B p ∧ price p.1 = old G U a b B u ∧ Fits B p L := by
  obtain ⟨f,s,o⟩ := old_spec G U a b B L u h m
  let z := extend G U a (old G U a b B u)
  have feas : Feasible G U a b B z := lifted G U a b ((paths_iff ..).mp f)
  have opt (t) (q : Feasible G U a b B t) : dot cost t ≤ dot cost z := by
    rw [cost_eq,cost_eq]
    exact o (price t) ((exact_projection ..).mpr ⟨_,q,rfl⟩)
  obtain ⟨y,e⟩ := (exact_iff (zero_dual G U b)).mpr ⟨feas,opt⟩
  exact ⟨(z,y),e,rfl,m,s⟩

theorem old_packet (h : Paths G U a b B (Maker.seed U u))
    (m : Small (coeffBits (Fintype.card V) L) (4*B))
    (l : Tags (Fintype.card V)) :
    ∃ p w, Valid G U a b B p ∧ fixed G U a b B l p L = some w ∧
      Emit.audit G U a b B L w = true ∧ Emit.proposal U L w = Maker.single G U B u a b := by
  obtain ⟨p,q,t,k⟩ := old_plan G U a b B L u h m
  obtain ⟨w,e⟩ := Option.isSome_iff_exists.mp ((fixed_iff G U a b B l p L).mpr ⟨q,k⟩)
  obtain ⟨c,s⟩ := fixed_spec G U a b B l p e
  rw [t] at s
  exact ⟨p,w,q,e,c,s⟩

theorem mass_equal {p q : Plan V} (f : Valid G U a b B p) (g : Valid G U a b B q) :
    ∑ i, price p.1 i = ∑ i, price q.1 i := by
  have e := le_antisymm (f.optimal _ g.project) (g.optimal _ f.project)
  simpa [dot,Emit.objective] using e.symm
end Directed.Potential
