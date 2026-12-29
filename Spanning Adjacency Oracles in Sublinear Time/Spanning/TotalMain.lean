import Spanning.TotalTail

namespace Spanning.Total
open Memory Memory.Register Memory.Bounds Random Adjacency Finset
variable {n L R : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [FloorSemiring K] {ε : K}

def build (R : ℕ) (z : Port.Tape n L R) (I : Input n) : CPU.Task (Store n) :=
  if hn : 2 ≤ n then
    run hn R (fun v => initialCell L v 0) (blankBanks L (Port.canonical hn).base) z I
  else ⟨none,0⟩

def Safe (I : Input n) (g : CPU.Task (Store n)) :=
  valid g.val ∧ graph I g.val ⊆ I.graph ∧ Answers (reader n) g.val I (graph I g.val)

open Classical in
theorem theorem_1_1_upper (n : ℕ) (ep : 0 < ε) (es : ε < 1) :
    let L := Nat.clog 2 n
    let R := State.factor (Sampling.Machine.resolution ε n) L
    let T := Port.Tape n L R
    Polylog reader (fun _ _ => True) ∧
    Fintype.card T = 2^(bits n L R) ∧
    (bits n L R:K) ≤ 32768000*n*(L:K)^6/ε ∧
    ∀ I : Input n,
      (∀ z : T, Safe I (build R z I) ∧
        ((build R z I).steps:K) ≤ 3081216000*n*(L:K)^6/ε+10*L+15) ∧
      (univ.filter fun z : T => ¬Sound I ε (build R z I).val).card*n^95 ≤ Fintype.card T := by
  intro L R T
  refine ⟨fast,Port.tape_card ..,?_⟩
  by_cases hn : 2 ≤ n
  · refine ⟨bits_le hn ep es,fun I => ?_⟩
    simp only [build,dite_eq_left hn]
    refine ⟨fun z => ⟨⟨valid_all hn ep es I _ _ z,consistent I _⟩,?_⟩,
      total_tail hn ep es I _ _⟩
    apply le_trans _ (CPU.query_time hn ep es)
    apply Nat.cast_le.mpr
    apply (clock_cost ..).trans
    unfold CPU.queryLimit R L
    omega
  · have tiny : L = 0 := Nat.clog_of_right_le_one (by omega : n ≤ 1) 2
    have free : bits n L R = 0 := by rw [bits,tiny]; simp
    refine ⟨by rw [free,Nat.cast_zero]; exact div_nonneg (by positivity) ep.le,fun I => ?_⟩
    have g := tiny_graph I (by omega)
    have h : graph I none = ∅ := by simp [graph,g]
    have good : Sound I ε none := by
      rw [Sound,h,g]
      exact ⟨⟨Subset.rfl,fun _ _ => Iff.rfl⟩,by simp; positivity⟩
    simp only [build,dite_eq_right hn]
    refine ⟨fun _ => ⟨⟨by simp [valid],consistent I none⟩,?_⟩,by simp [good]⟩
    rw [Nat.cast_zero]
    exact add_nonneg (add_nonneg (div_nonneg (by positivity) ep.le) (by positivity)) (by positivity)

end Spanning.Total
