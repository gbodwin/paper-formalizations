import Spanning.RootAvailable
import Spanning.LevelEntire

namespace Spanning.Levels
open Finset Scales Analysis

open Classical in
theorem real_family {f : ℕ → ℕ} (a : Poly f) :
    ∃ t e N, Poly t ∧ Poly e ∧ ∀ n ≥ N, ∀ (ρ : ℝ), 1 ≤ ρ →
      ∃ A B, Encodes ρ n A B ∧ ∀ (I : Input n),
      let j := Nat.clog 2 n*100
      let m := counts I j A B
      let bound := (t n:ℝ)*(n+I.graph.card/ρ)
      ∃ b : ℕ, (b:ℝ) ≤ bound ∧ Fintype.card (Toss I (f n) j m) = 2^b ∧
        (∀ (z : Toss I (f n) j m) (u : Requests n),
          let q := numerical I (f n) j A B z u
          (q.steps:ℝ) ≤ bound ∧ Answers I q.val (returned I q.val) ∧
            Spanner I.graph (returned I q.val) (2*(f n+1)-1)) ∧
        n^93*(univ.filter fun z : Toss I (f n) j m =>
          ∃ u, (e n:ℝ)*(n*root n (f n+1)*ρ^2) <
            ((returned I (numerical I (f n) j A B z u).val).card:ℝ)).card ≤ 2^b := by
  obtain ⟨t,e,N,ht,he,h⟩ := entire_family (K := ℝ) a
  refine ⟨t,e,N+1,ht,he,fun n hn ρ hp => ?_⟩
  obtain ⟨A,B,ok,b⟩ := h n (by omega) ρ hp
  obtain ⟨p,q⟩ := root_nat (show 1 ≤ n by omega) (Nat.succ_pos (f n))
  exact ⟨A,B,ok,fun I => b I _ p q⟩

end Spanning.Levels
