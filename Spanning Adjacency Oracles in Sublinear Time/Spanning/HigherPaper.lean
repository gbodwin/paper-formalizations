import Spanning.HigherReal
import Spanning.ClientBindings
import Spanning.GrowthPrices
import Spanning.FairChance

namespace Spanning.Levels
open Scales Analysis Finset

def responseTime (n : ℕ) := 10*height n+27

theorem response_poly : Poly responseTime :=
  ((constant 10).mul height_poly).add (constant 27)

/-- The source parameter k is the number of rounds, including the
last round without promotions. The internal machine takes k−1. -/
theorem paper_family {k : ℕ → ℕ} (poly : Poly k) (pos : ∀ n, 0 < k n) :
    ∃ t e N, Poly t ∧ Poly e ∧ Poly responseTime ∧
    ∀ n ≥ N, ∀ (ρ : ℝ), 1 ≤ ρ →
      ∃ A B, Encodes ρ n A B ∧ ∀ I : Input n,
      let j := Nat.clog 2 n*100
      let m := counts I j A B
      let T := Toss I (k n-1) j m
      let bound := (t n:ℝ)*(n+I.graph.card/ρ)
      ∃ b : ℕ, (b:ℝ) ≤ bound ∧ Fintype.card T = 2^b ∧
        (∀ (z : T) (u : Requests n),
          let q := numerical I (k n-1) j A B z u
          let H := returned I q.val
          (q.steps:ℝ) ≤ bound ∧ Answers I q.val H ∧ Spanner I.graph H (2*k n-1) ∧
            Adaptive.Works I H (Adaptive.pair (fullResponse q.val I) (edgeResponse q.val))
              (responseTime n)) ∧
        1-1/(n:ℝ)^93 ≤ chance (fun z : T => ∀ u,
          let q := numerical I (k n-1) j A B z u
          ((returned I q.val).card:ℝ) ≤ (e n:ℝ)*(n*root n (k n)*ρ^2)) := by
  classical
  have reduced : Poly (fun n => k n-1) := by
    obtain ⟨c,d,N,h⟩ := poly
    exact ⟨c,d,N,fun n large => (Nat.sub_le _ _).trans (h n large)⟩
  obtain ⟨t,e,N,p,q,a⟩ := real_family reduced
  refine ⟨t,e,N+2,p,q,response_poly,fun n hn ρ hp => ?_⟩
  obtain ⟨A,B,enc,g⟩ := a n (by omega) ρ hp
  refine ⟨A,B,enc,fun I => ?_⟩
  obtain ⟨b,cost,card,all,bad⟩ := g I
  have eq : k n-1+1 = k n := Nat.sub_add_cancel (pos n)
  dsimp only at all bad
  rw [eq] at bad
  rw [mul_comm,← card] at bad
  refine ⟨b,cost,card,fun z u => ?_,?_⟩
  · obtain ⟨time,answers,stretch⟩ := all z u
    rw [eq] at stretch
    exact ⟨time,answers,stretch,Adaptive.higher answers⟩
  · refine high_chance _ _ ?_ (by omega : 1 ≤ n) ?_ bad
    · intro z no
      by_contra! h
      exact no h
    · rw [card]
      positivity

end Spanning.Levels
