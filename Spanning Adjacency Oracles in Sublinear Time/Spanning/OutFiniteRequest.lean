import Spanning.OutWidth

namespace Spanning.Out
open Finset Sampling.Machine Scales Adjacency
variable {n c C : ℕ} {ε : ℝ}

theorem finite_request (source : Holm c C) (cp : 0 < C)
    (hn : 2 ≤ n) (ep : 0 < ε) (es : ε ≤ 1) :
    ∃ d ≤ c*Nat.clog 2 n+2*C*(n+1), c*Nat.clog 2 n ≤ d ∧ 0 < d ∧
    Polylog optional (fun _ _ => True) ∧
    ∀ I : Input n,
      pool I.graph d = pool I.graph (request n c C ε) ∧
      (∀ x : SeedFor I d, let q := obtainOracle I d x
        (q.steps:ℝ) ≤ (n:ℝ)*rate n c C/ε ∧ (∀ a, q.val = some a → RAM.Readable a) ∧
          Answers (optional n) q.val I (accepted I q.val) ∧ Spans I.graph (accepted I q.val)) ∧
      (∃ b : ℕ, (b:ℝ) ≤ (n:ℝ)*rate n c C/ε ∧ Fintype.card (SeedFor I d) = 2^b) ∧
      1-1/(n:ℝ)^93 ≤ chance (fun x : SeedFor I d =>
        ((accepted I (obtainOracle I d x).val).card:ℝ) ≤ (1+ε)*n) := by
  let δ := resolution ε n
  have low : ε ≤ δ := le_max_left ..
  have dp := ep.trans_le low
  have ds : δ ≤ 1 := by
    apply max_le es
    rw [div_le_iff₀ (by positivity : (0:ℝ) < n+1),one_mul]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have smaller : (n:ℝ)*rate n c C/δ ≤ (n:ℝ)*rate n c C/ε :=
    div_le_div_of_nonneg_left (by positivity) ep low
  obtain ⟨pos,lim,_⟩ := request_ok n c cp dp
  refine ⟨_,request_width ep c C n,lim,pos,reader_cost,fun I => ?_⟩
  obtain ⟨_,u,b,cost,count,bad⟩ := total_alternative source cp I hn dp ds
  refine ⟨same_pool I cp ep c,fun x => ⟨(u x).1.trans smaller,(u x).2⟩,
    ⟨b,cost.trans smaller,count⟩,?_⟩
  rw [mul_comm,← count] at bad
  refine high_chance _ _ ?_ (by omega : 1 ≤ n) ?_ bad
  · intro z notSmall
    exact lt_of_not_ge (fun k => notSmall ((resolution_size ep _ _).mp k))
  · rw [count]
    positivity

end Spanning.Out
