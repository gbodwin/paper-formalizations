import Spanning.AccuracyCode
import Spanning.FairChance

namespace Spanning.Total
open Random Scales Sampling.Machine State Finset

/-- The code is chosen solely from n and the requested accuracy. The
algorithm receives integers. The analysis retains the original real ε. -/
theorem coded_upper {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (ep : 0 < ε) (es : ε < 1) :
    ∃ A B : ℕ, 0 < A ∧ A < B ∧ B ≤ (2^Nat.clog 2 n)^7 ∧
    let q := loadParams n A B
    let L := q.val.1.val
    let R := q.val.2.val
    let T := Port.Tape n L R
    let limit := (softRate n:ℝ)*n/ε
    L = Nat.clog 2 n ∧ R ≤ L*(n+1) ∧
    Fintype.card T = 2^bits n L R ∧ (bits n L R:ℝ) ≤ limit ∧
    ∀ I : Input n,
      (∀ z : T, Reliable I (build R z I).val ∧
        ((q.steps+(build R z I).steps:ℕ):ℝ) ≤ limit + startup n) ∧
      1-1/(n:ℝ)^95 ≤ chance (fun z : T =>
        ((robust I (build R z I).val).card:ℝ) ≤ (1+ε)*n) := by
  let L := Nat.clog 2 n
  let R := factor (resolution ε n) L
  obtain ⟨a,b,c,l,r,cost⟩ := encode_accuracy hn ep es
  refine ⟨L,R,a,b,c,?_⟩
  dsimp only
  rw [l,r]
  obtain ⟨bound,count,bit,g⟩ := guarded_upper.2.2 n ε ep es
  refine ⟨rfl,bound,count,bit,fun I => ⟨fun z => ⟨((g I).1 z).1,?_⟩,?_⟩⟩
  · rw [Nat.add_comm,Nat.cast_add]
    exact add_le_add ((g I).1 z).2 (Nat.cast_le.mpr cost)
  · have p : 0 < Fintype.card (Port.Tape n L R) := by
      unfold R L
      rw [count]
      positivity
    exact high_chance _ _ (fun _ h => lt_of_not_ge h) (by omega : 1 ≤ n) p (g I).2

end Spanning.Total
