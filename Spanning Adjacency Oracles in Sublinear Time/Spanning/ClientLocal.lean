import Spanning.GuardedUpper

namespace Spanning.Total
open Memory Random Adjacency Finset
variable {n L R : ℕ} {ε : ℝ}

/-- Each query recomputes the table with exactly the same tape. The
client picks the interface. No service state survives a request. -/
def recompute (I : Input n) (z : Port.Tape n L R) : Adaptive.Service n := fun e =>
  let t := build R z I
  let a := Adaptive.pair ((guarded n).ordinary t.val I.adj) ((guarded n).promised t.val) e
  ⟨a.val,t.steps+a.steps⟩

theorem guarded_time (s : Store n) (I : Input n) (e : Adaptive.Request n) :
    (Adaptive.pair ((guarded n).ordinary s I.adj) ((guarded n).promised s) e).steps ≤
      5*height n+12 := by
  have c := CPU.lookup_eq n
  unfold CPU.lookupCost at c
  cases s <;> simp only [Adaptive.pair,guarded,withMatrix] <;> split <;>
    simp only [readSSS,withMatrix] <;> omega

theorem shared_client (I : Input n) (hn : 2 ≤ n) (z : Port.Tape n L R) :
    Adaptive.Works I (robust I (build R z I).val) (recompute I z) (CPU.queryLimit n L R) := by
  apply Adaptive.simulation
  intro e h
  have g := guarded_answers I (build R z I).val
  constructor
  · simp only [recompute,Adaptive.pair]
    split
    · exact g.2 _ _ (h (by assumption))
    · exact g.1 _ _
  · have b : (build R z I).steps ≤ 4*CPU.allowance n L R+3 := by
      rw [build,dite_eq_left hn]
      exact clock_cost ..
    exact (Nat.add_le_add b (guarded_time _ I e)).trans (by unfold CPU.queryLimit; omega)

open Classical in
theorem guarded_lca (hn : 2 ≤ n) (ep : 0 < ε) (es : ε < 1) :
    let L := Nat.clog 2 n
    let R := State.factor (Sampling.Machine.resolution ε n) L
    let T := Port.Tape n L R
    let cost := CPU.queryLimit n L R
    Fintype.card T = 2^bits n L R ∧ (cost:ℝ) ≤ (softRate n:ℝ)*n/ε ∧
    ∀ I : Input n,
      (∀ z : T, let H := robust I (build R z I).val
        Spans I.graph H ∧ Adaptive.Works I H (recompute I z) cost) ∧
      (univ.filter fun z : T =>
        (1+ε)*n < ((robust I (build R z I).val).card:ℝ)).card*n^95 ≤ Fintype.card T := by
  intro L R T cost
  obtain ⟨_,eq,_,h⟩ := guarded_upper.2.2 n ε ep es
  exact ⟨eq,(CPU.query_time hn ep es).trans (soft_bound (by omega : 1 ≤ n) ep es).2,
    fun I => ⟨fun z => ⟨((h I).1 z).1.2.1,shared_client I hn z⟩,(h I).2⟩⟩

end Spanning.Total
