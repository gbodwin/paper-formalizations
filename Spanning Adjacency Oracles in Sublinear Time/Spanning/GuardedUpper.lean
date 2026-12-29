import Spanning.GuardedSSS

namespace Spanning.Total
open Random Adjacency Finset Scales
variable {n : ℕ} {ε : ℝ}

def Reliable (I : Input n) (s : Store n) :=
  valid s ∧ Spans I.graph (robust I s) ∧ Answers (guarded n) s I (robust I s) ∧
    Adaptive.Works I (robust I s)
      (Adaptive.pair ((guarded n).ordinary s I.adj) ((guarded n).promised s)) (time n 12 1)

theorem make_reliable (I : Input n) (s : Store n) (ok : valid s)
    (span : Spans I.graph (robust I s)) : Reliable I s :=
  ⟨ok,span,guarded_answers I s,Adaptive.reader (guarded_answers I s) (guarded_fast n s)⟩

open Classical in
theorem guarded_upper :
    Poly softRate ∧ Polylog guarded (fun _ _ => True) ∧
      ∀ (n : ℕ) (ε : ℝ), 0 < ε → ε < 1 →
        let L := Nat.clog 2 n
        let R := State.factor (Sampling.Machine.resolution ε n) L
        let T := Port.Tape n L R
        let budget := (softRate n:ℝ)*n/ε
        R ≤ L*(n+1) ∧ Fintype.card T = 2^bits n L R ∧ (bits n L R:ℝ) ≤ budget ∧
        ∀ I : Input n,
          (∀ z : T, Reliable I (build R z I).val ∧ ((build R z I).steps:ℝ) ≤ budget) ∧
          (univ.filter fun z : T =>
            (1+ε)*n < ((robust I (build R z I).val).card:ℝ)).card*n^95 ≤ Fintype.card T := by
  refine ⟨soft_rate_poly,⟨12,1,fun n s _ => guarded_fast n s⟩,?_⟩
  intro n ε ep es L R T budget
  obtain ⟨_,count,bit,all⟩ := theorem_1_1_upper n ep es
  refine ⟨Sampling.Machine.counter_limit ep n L,count,?_⟩
  by_cases hn : 2 ≤ n
  · obtain ⟨u,h⟩ := soft_bound (show 1 ≤ n by omega) ep es
    refine ⟨bit.trans u,fun I => ⟨fun z => ?_,?_⟩⟩
    · obtain ⟨safe,t⟩ := (all I).1 z
      refine ⟨make_reliable I _ safe.1 ?_,t.trans h⟩
      rw [build,dite_eq_left hn]
      exact robust_run hn ep es I _ _ z
    · simp only [build,dite_eq_left hn]
      exact robust_size hn ep es I _ _
  · have free : L = 0 := Nat.clog_of_right_le_one (by omega : n ≤ 1) 2
    have bound : 0 ≤ budget := div_nonneg (by positivity) ep.le
    refine ⟨by rw [bits,free]; simpa using bound,fun I => ?_⟩
    simp only [build,dite_eq_right hn]
    refine ⟨fun _ => ⟨make_reliable I none (by simp [valid])
      ⟨Subset.rfl,fun _ _ => Iff.rfl⟩,by simpa using bound⟩,?_⟩
    have small : ((robust I none).card:ℝ) ≤ (1+ε)*n := by
      rw [robust,tiny_graph I (by omega),card_empty,Nat.cast_zero]
      positivity
    simp [not_lt_of_ge small]

end Spanning.Total
