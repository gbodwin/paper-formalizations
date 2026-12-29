import Better.Rectangle
import Better.Arrivals
namespace Better.Balls
open Finset
variable {V : Type*} [Fintype V] {G H J : SimpleGraph V} {a b D E K F Q₀ Z : ℕ}
  {I : Initial G H a b D E K F Q₀ Z} {x y : V} {n : ℕ} {P : Ledger V}

open Contact
/-- Full greedy purchases. J is an auxiliary union of unit edges, never used
in the violation test. L records the H-missing arrival vertices of each
whole geodesic, newest first. -/
inductive Sweep (I : Initial G H a b D E K F Q₀ Z) :
    Ledger V → SimpleGraph V → List (Finset V) → Prop
  | start : Sweep I (fun _ => ∅) H []
  | buy {P J L x y n} (prev : Sweep I P J L) (t : Track I x y n)
      (fx : Free G I.B x) (fy : Free G I.B y) (av : t.Avoid)
      (fail : ¬Price G H P x y (n+allowance b D F))
      (opt : ∀ w : Walk (arcs G) x y n, (missing J t.w).card ≤ (missing J w).card)
      {T : SimpleGraph V} (inc : J ≤ T) (sub : T ≤ G)
      (cost : T.edgeSet.ncard ≤ J.edgeSet.ncard + (missing J t.w).card)
      (exactPath : ExactClass G T (vertices t.w)) :
      Sweep I (t.buy P) T (heads H t.w :: L)

namespace Sweep
variable {L : List (Finset V)}

theorem generated (run : Sweep I P J L) {W : OrderPlan I} (key : W.key = fun _ => 0) :
    Generated I W P := by
  induction run with
  | start => exact .empty
  | buy _ t fx fy av fail _ _ _ _ _ ih => exact ih.buy t fx fy (by simp [key]) av fail

theorem graphs (run : Sweep I P J L) :
    H ≤ J ∧ J ≤ G ∧ (∀ S ∈ L, ExactClass G J S) ∧
    ∀ c, ∀ p ∈ P c, J.edist p.1 p.2 ≤ G.edist p.1 p.2 := by
  induction run with
  | start => exact ⟨le_rfl,I.sub,by simp⟩
  | buy _ t _ _ _ _ _ inc sub _ path ih =>
    refine ⟨ih.1.trans inc,sub,?_,?_⟩
    · intro S h
      rcases List.mem_cons.mp h with rfl|old
      · exact fun v hv w hw => path v (heads_sub _ hv) w (heads_sub _ hw)
      exact fun v hv w hw => (SimpleGraph.edist_anti inc).trans (ih.2.2.1 S old v hv w hw)
    intro c p hp
    rcases (t.bought _ _ _).mp hp with old|fresh
    · exact (SimpleGraph.edist_anti inc).trans (ih.2.2.2 c p old)
    obtain ⟨q,hq,_,rfl⟩ := (t.has_ticket _ _).mp fresh
    have z := t.legal q hq
    exact path _ (mem_vertices _ _ (z.nonempty.le.trans z.bound)) _ (mem_vertices _ _ z.bound)

/-- Each old purchase is debited at most once on a later path. Charges
past the first E arrivals per vertex are divided by E globally. -/
theorem account (run : Sweep I P J L) :
    E*J.edgeSet.ncard ≤ E*H.edgeSet.ncard + E*reserve E L + total L := by
  classical
  induction run with
  | start => simp [reserve,total,load]
  | @buy P J L x y n prev t _ _ _ _ opt T inc sub cost path ih =>
    obtain ⟨hj,jg,cl,_⟩ := prev.graphs
    have step := reserve_growth E _ _ (heads_mono t.w hj) L
      (fun S h => head_unique jg t.dist t.w opt S (cl S h))
    rw [head_count t.dist] at step
    apply (Nat.mul_le_mul_left E cost).trans
    rw [mul_add,total]
    omega

theorem count (run : Sweep I P J L) (hb : 0 < b) (hz : 0 < Z) :
    (I.closePairs (fun _ => ∅)).card + L.length * (b^3*Z)^2 ≤ (I.closePairs P).card := by
  induction run with
  | start => simp
  | buy _ t _ _ _ fail _ _ _ _ _ ih =>
    rw [List.length_cons,add_mul,one_mul,← add_assoc]
    exact (Nat.add_le_add_right ih _).trans (t.pair_gain hb hz fail)

theorem process (run : Sweep I P J L) (hb : 0 < b) (x y : V) :
    ∃ P' J' L', Sweep I P' J' L' ∧ P ≤ P' ∧ Ready I P' x y := by
  by_cases ok : Ready I P x y
  · exact ⟨_,_,_,run,le_rfl,ok⟩
  unfold Ready at ok
  push Not at ok
  obtain ⟨fx,fy,n,d,fail⟩ := ok
  obtain ⟨t,av,opt⟩ := tie_track I hb run.graphs.1 fx fy d
  obtain ⟨T,inc,sub,cost,path⟩ := add_walk run.graphs.2.1 d t.w
  refine ⟨_,_,_,run.buy t fx fy av fail opt inc sub cost path,t.buy_mono _,?_⟩
  intro _ _ m eq
  have e : n = m := by exact_mod_cast d.symm.trans eq
  exact (t.fixed P).weaken (by omega)

theorem complete (I : Initial G H a b D E K F Q₀ Z) (hb : 0 < b)
    (pairs : Finset (V × V)) :
    ∃ P J L, Sweep I P J L ∧ ∀ p ∈ pairs, Ready I P p.1 p.2 := by
  classical
  induction pairs using Finset.induction_on with
  | empty => exact ⟨_,_,_,.start,by simp⟩
  | @insert p pairs _ ih =>
    obtain ⟨P,J,L,run,doneP⟩ := ih
    obtain ⟨P',J',L',new,le,ready⟩ := run.process hb p.1 p.2
    refine ⟨_,_,_,new,?_⟩
    intro q hq
    rcases mem_insert.mp hq with rfl|old
    · exact ready
    exact fun fx fy n h => (doneP q old fx fy n h).mono le

theorem correct (run : Sweep I P J L) (doneP : ∀ x y, Ready I P x y) :
    Spans G J (ErrorBound b D F) := by
  obtain ⟨hj,jg,_,pay⟩ := run.graphs
  apply lemma_nineteen (B := I.B) (D := radiusCost b D) (A := allowance b D F) jg
  · intro c r hc u v hu hv
    exact (SimpleGraph.edist_anti hj).trans (I.guardB c r hc u v hu hv)
  · intro c r hc x hx y hy
    exact (SimpleGraph.edist_anti hj).trans (I.cheapB c r hc x hx y hy)
  intro x y fx fy
  by_cases hr : G.Reachable x y
  · obtain ⟨w,e⟩ := hr.exists_walk_length_eq_edist
    have p := doneP x y fx fy w.length e.symm
    rw [← e,← Nat.cast_add]
    exact p.realize hj pay
  rw [SimpleGraph.edist_eq_top_of_not_reachable hr,top_add]
  exact le_top
end Sweep
end Better.Balls
