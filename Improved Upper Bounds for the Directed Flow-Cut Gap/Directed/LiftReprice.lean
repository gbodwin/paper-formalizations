import Directed.LiftPrices
namespace Directed.Potential
open Finset Poly Height
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    (U : Finset V) (a b : V) (B : ℚ) {n k : ℕ} (ix : V ≃ Fin n)

def reprice (x : V → ℚ) (l : Tags n) : Fin n → ℚ :=
  Maker.solve (Poly.flip (rows G U a b ix l)) (opp Emit.objective)
    (opp (bills G U a b B ix l)) (fun _ => 0) x

theorem reprice_spec {x : V → ℚ} (l : Tags n) (h : Paths G U a b B x)
    (m : Small k (4*B)) :
    let z := reprice G U a b B ix x l
    (∀ i, Small (radius (n+1) k + 1) (z i)) ∧
      ((∃ y, Priced G U a b B ix x l y) ↔
        dot Emit.objective x = dot (bills G U a b B ix l) z) ∧
      LP.Dual (rows G U a b ix l) Emit.objective z := by
  intro z
  let A := rows G U a b ix l
  let c := bills G U a b B ix l
  obtain ⟨p,r,t⟩ := restricted G U a b B ix l h m
  have f : LP.Primal (Poly.flip A) (opp Emit.objective) (fun _ => 0) := by
    rw [flip_dual]; simp [LP.Dual,Emit.objective]
  have g : LP.Dual (Poly.flip A) (opp c) x := by
    refine ⟨p.1,fun i => ?_⟩
    simp only [Poly.flip,opp,neg_mul,sum_neg_distrib,neg_le_neg_iff]
    exact p.2 i
  have j : ∀ i, Small k (opp (Emit.objective (V:=V)) i) := by
    intro i; simp only [opp,Emit.objective,neg_neg]; exact one _
  obtain ⟨u,s,v,d,e,_⟩ := solved f g (fun i l => (r l i).neg) j (fun i => (t i).neg)
  have q : LP.Dual A Emit.objective z := flip_dual.mp u
  rw [Fintype.card_fin] at s
  refine ⟨s,⟨?_,fun eq => ⟨_,q,eq⟩⟩,q⟩
  rintro ⟨y,yh,eq⟩
  have opt : dot (opp c) y ≤ dot (opp c) z :=
    (LP.weak (flip_dual.mpr yh) d).trans_eq e.symm
  rw [opp_dot,opp_dot,neg_le_neg_iff] at opt
  exact le_antisymm (LP.weak p q) (opt.trans_eq eq.symm)

def wins (x : V → ℚ) (l : Tags n) :=
  decide (dot Emit.objective x = dot (bills G U a b B ix l) (reprice G U a b B ix x l))

theorem wins_iff {x : V → ℚ} (l : Tags n) (h : Paths G U a b B x) :
    wins G U a b B ix x l = true ↔ ∃ y, Priced G U a b B ix x l y := by
  rw [wins,decide_eq_true_eq]
  exact (reprice_spec G U a b B ix l h (input _)).2.1.symm

def complete (e : ℕ) (x : V → ℚ) (l : Tags n) : Emit.Wire n e :=
  let y := reprice G U a b B ix x l
  Emit.serialize ix (packet e x l y)

theorem complete_spec {x : V → ℚ} (l : Tags n) (h : Paths G U a b B x)
    (m : Small k (4*B)) {e : ℕ} (le : radius (n+1) k ≤ e)
    (s : ∀ i, Small (e+1) (x i)) (w : wins G U a b B ix x l = true) :
    let p := Emit.parse ix (complete G U a b B ix e x l)
    Emit.inspect G U a b ix B p = true ∧ readX p = x := by
  obtain ⟨sm,_,q⟩ := reprice_spec G U a b B ix l h m
  simp only [complete,Emit.roundtrip]
  exact packet_ok G U a b B ix h ⟨q,of_decide_eq_true w⟩ s
    (fun i => (sm i).mono (Nat.succ_le_succ le))
end Directed.Potential
