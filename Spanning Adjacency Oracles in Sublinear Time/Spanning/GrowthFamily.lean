import Spanning.GrowthCost

namespace Spanning.Levels
open Finset Scales
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [FloorSemiring K]

def Bound {n : ℕ} (I : Input n) (k t e : ℕ) (r ρ : K) (g : Memory.CPU.Task (Option (Index n))) :=
  (g.steps:K) ≤ t*(n+I.graph.card/ρ) ∧
  ∃ q H, g.val = some q ∧ Serves I q H ∧ Spanner I.graph H (2*(k+1)-1) ∧
    (H.card:K) ≤ e*(n*r*ρ^2)

open Classical in
theorem polylog_rounds {k : ℕ → ℕ} (a : Poly k) :
    ∃ t e N, Poly t ∧ Poly e ∧ ∀ n ≥ N, ∀ (I : Input n) (r ρ : K) (A B : ℕ),
      1 ≤ r → r^(k n+1) = n → 0 < B → B ≤ A → ρ = (A:K)/B →
      let j := Nat.clog 2 n*100
      let m := counts I j A B
      n^93*(univ.filter fun x : Toss I (k n) j m =>
        ¬∀ u, Bound I (k n) (t n) (e n) r ρ (numerical I (k n) j A B x u)).card ≤
        Fintype.card (Toss I (k n) j m) := by
  obtain ⟨N,u⟩ := (a.add (constant 1)).eventual
  obtain ⟨time,size⟩ := factors_poly a
  refine ⟨_,_,N,time,size,?_⟩
  intro n hn I r ρ A B hr er bp ba ratio j m
  obtain ⟨large,le⟩ := u n hn
  have hp : 1 ≤ ρ := by
    rw [ratio,le_div_iff₀ (by exact_mod_cast bp : (0:K) < B),one_mul]
    exact_mod_cast ba
  apply le_trans _ (rational_input I large le hr er bp ba ratio)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro x hx
  obtain ⟨mem,bad⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨mem,fun v => bad fun init => ?_⟩
  obtain ⟨fee,q,H,eq,s,stretch,count⟩ := v init
  exact ⟨fee.trans (time_scale I large hp (k n) j),q,H,eq,s,stretch,
    count.trans (card_scale n (k n) j hr hp)⟩

end Spanning.Levels
