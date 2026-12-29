import Better.Prefix
namespace Better.Balls
open Finset
variable {V : Type*} [Fintype V] {G H : SimpleGraph V} {a b D E K F Q₀ Z : ℕ}
  {I : Initial G H a b D E K F Q₀ Z} {x y : V} {n : ℕ} {P : Ledger V} {W : OrderPlan I}

def Served (I : Initial G H a b D E K F Q₀ Z) (P : Ledger V) (x y : V) :=
  Free G I.B x → Free G I.B y → ∀ n : ℕ, G.edist x y = n →
    Price G H P x y (n+allowance b D F+radiusCost b D)

/-- The pretest is on the actual prefix pair with the original allowance.
The suffix is paid once per final query, never used as a virtual edge. -/
theorem Generated.process_rim (run : Generated I W P) (prior : Outer I P)
    (tied : W.key = fun _ => 0) (hb : 0 < b) (x y : V) :
    ∃ J, Generated I W J ∧ Outer I J ∧ P ≤ J ∧ Served I J x y := by
  by_cases ok : Served I P x y
  · exact ⟨P,run,prior,le_rfl,ok⟩
  unfold Served at ok
  push Not at ok
  obtain ⟨fx,fy,n,d,fail⟩ := ok
  obtain ⟨t,av⟩ := choose_track I hb fx fy d
  obtain ⟨z,i,s,le,fz,avoid,rim,cheap⟩ := t.trim av fy
  have bad : ¬Price G H P x z (i+allowance b D F) :=
    fun u => fail (.add u (.real cheap) (by omega))
  refine ⟨s.buy P,run.buy s fx fz (by rw [tied]) avoid bad,
    s.keep_outer rim prior,s.buy_mono _,?_⟩
  intro _ _ m e
  have : n = m := by exact_mod_cast d.symm.trans e
  exact .add (s.fixed P) (.real cheap) (by omega)

theorem rim_completion (I : Initial G H a b D E K F Q₀ Z) (W : OrderPlan I)
    (tied : W.key = fun _ => 0) (hb : 0 < b) (S : Finset (V × V)) :
    ∃ P, Generated I W P ∧ Outer I P ∧ ∀ p ∈ S, Served I P p.1 p.2 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨_,.empty,fun _ _ h => False.elim (notMem_empty _ h),by simp⟩
  | @insert p S _ ih =>
    obtain ⟨P,run,outer,old⟩ := ih
    obtain ⟨J,next,rim,le,ok⟩ := run.process_rim outer tied hb p.1 p.2
    refine ⟨_,next,rim,?_⟩
    intro q h
    rcases mem_insert.mp h with rfl|mem
    · exact ok
    exact fun fx fy n d => (old q mem fx fy n d).mono le

theorem Generated.pay_rim (run : Generated I W P) (outer : Outer I P)
    {c : V} (gate : Gate I c) :
    ∃ J ≤ G, J.edgeSet.ncard ≤ E*(I.region c).card ∧
      ∀ p ∈ P c, J.edist p.1 p.2 ≤ G.edist p.1 p.2 := by
  let S := I.region c
  obtain ⟨X,bound,hit⟩ := gate
  obtain ⟨T,sub,cost,paid⟩ := hub_trees (G.induce (S : Set V)) X
  obtain ⟨L,le,lc,dist⟩ := lift_graph G S sub
  change T.edgeSet.ncard ≤ X.card * Fintype.card ↥S at cost
  rw [Fintype.card_coe] at cost
  refine ⟨L,le,lc.trans (cost.trans (Nat.mul_le_mul_right _ bound)),?_⟩
  intro p hp
  obtain ⟨n,w,d,inside⟩ := (run.valid c p hp).2
  have l : p.1 ∈ S := by simpa only [w.first] using inside 0 (by omega)
  have r : p.2 ∈ S := by simpa only [w.last] using inside n le_rfl
  have path := induced_length w S inside l r
  have m := run.core hp
  obtain ⟨z,hz,via⟩ := hit ⟨_,l⟩ ⟨_,r⟩ (in_ball.mp m.1) (outer c p hp) m.2.2
    (SimpleGraph.edist_ne_top_iff_reachable.mp (ne_top_of_le_ne_top (by simp) path))
  rw [d]
  exact (dist ⟨_,l⟩ ⟨_,r⟩).trans ((paid z hz _ _ via).le.trans path)
end Better.Balls
