import Ram.Batch
namespace Directed.Ram
open Serial Difference Adaptive Maker
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    {m : ℕ} {L : ℝ}

def ceiling (n C : ℕ) := total n ((n+1)*(C+1)) (tapeBound n C)

theorem major {n : ℕ} (hn : 0 < n) (C : ℕ) :
    total n (Maker.rounds n*(C+1)) (lengthBound n C) ≤ ceiling n C := by
  have l : n.log2 ≤ n := ((Nat.log2_lt hn.ne').mpr Nat.lt_two_pow_self).le
  have h := (limits hn C).1
  unfold ceiling total finalFee front Maker.rounds
  gcongr

theorem certified (hn : 2 ≤ Fintype.card V) (hl : 1 ≤ L) (hu : L ≤ Fintype.card V)
    (he : (Fintype.card V:ℝ)^3 < logTwo (Fintype.card V)^m) (C : ℕ) :
    let n := Fintype.card V
    let z := result G ⌈L⌉₊ C
    let b := lengthBound n C
    b ≤ tapeBound n C ∧
    (∀ t, (z t).1 = deliver G ⌈L⌉₊ C t ∧ Program.Transversal G L (z t).1 ∧
      (t.length = b → (z t).2 ≤ ceiling n C)) ∧
    Fair.Code.fair b (fun t => if tooLarge n m L (z t).1 then 1 else 0) ≤ 1/(n:ℝ)^C := by
  intro n z b
  have p : 0 < n := by unfold n; omega
  have same := result_spec G (Nat.ceil_pos.mpr (zero_lt_one.trans_le hl)) (Nat.ceil_le.mpr hu) C
  obtain ⟨v,q⟩ := deadline G hn hl hu he C
  refine ⟨(limits p C).1,fun t => ⟨(same t).1,?_,fun e => ?_⟩,?_⟩
  · rw [show (z t).1 = _ from (same t).1]; exact v _
  · apply (same t).2.trans
    rw [e]; exact major p C
  simpa only [z,fun t => (same t).1] using! (show
      Fair.Code.fair b (fun t => if tooLarge n m L (deliver G ⌈L⌉₊ C t) then 1 else 0) ≤ 1/(n:ℝ)^C from q)
end Directed.Ram
