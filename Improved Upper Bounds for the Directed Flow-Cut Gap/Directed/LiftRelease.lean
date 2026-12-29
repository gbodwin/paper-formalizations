import Directed.LiftExample
namespace Directed.Potential
open Poly Height Finset Adaptive
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    {U : Finset V} {a b : V} {B L : ℚ} {k r : ℕ} {P : Finset (Pair V)}
    {w : Maker.Family V}

theorem bounded_plan {x} (f : Paths G U a b B x) (h : Small k (4*B)) :
    let n := Fintype.card V
    let e := radius (2*n+1) k
    ∃ p, Valid G U a b B p ∧ Compact e p.1 ∧ Compact e p.2 ∧
      (supp p.2).card ≤ 2*n := by
  have z := lifted G U a b ((paths_iff ..).mp f)
  have m := data_bound G U a b h
  obtain ⟨v,y,s,t,c,g,j,l⟩ := small_strong z (zero_dual G U b) (ternary G U b) m.rhs m.cost
  have card : Fintype.card (Col V) = 2*Fintype.card V := by
    rw [Fintype.card_sum,two_mul]
  rw [card] at g j l
  exact ⟨(v,y),⟨s,t,c⟩,g,j,l⟩

theorem active_query (v : OK G P U (Maker.real w) B) (hb : (0:ℝ) ≤ B)
    (m : Ready L (r+1) B w) (j : ↥P) :
    let n := Fintype.card V
    let a := j.val.1
    let b := j.val.2
    let q := query G U a b B
    (∃ t, q.Fits t) ∧ length q ≤ capacity (jointRows n) (jointCols n) (coeffBits n L) ∧
    (∃ p y, Valid G U a b B p ∧
      fixed G U a b B (guess G U a b (Emit.index V)) p L = some y ∧
      Emit.audit G U a b B L y = true ∧ Emit.proposal U L y = Maker.single G U B (w j) a b) := by
  intro n a b q
  have f : Paths G U a b B (Maker.seed U (w j)) :=
    feasible_seed (v.nn j) (v.cap j) (v.far j) hb
  exact ⟨(solvable ..).mpr ⟨_,f⟩,length_le (short G U a b B m.bound),
    old_packet G U a b B L (w j) f m.bound _⟩
end Directed.Potential
