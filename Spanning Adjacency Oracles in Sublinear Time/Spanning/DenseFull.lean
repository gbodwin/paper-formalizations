import Spanning.DenseTime

namespace Spanning.Lower
open Finset
variable {n p y C k : ℕ}

theorem connected_linear (s : Scheme n y 0) (big : 32*C+16 ≤ n) (small : 128*C*k ≤ n^2)
    (good : ∀ I : Input n, DenseBand I → (∀ x z, Reach I.graph x z) →
      s.coins.card ≤ C*(timelyFive s I p k).card) : n ≤ 192*C*p := by
  let F := Frame.make (show 4*(n/4) ≤ n by omega)
  apply linear_arithmetic (by omega) small
  apply frame_count F (clipped p s)
  intro σ z
  have h := good (F.test σ z) (F.dense (by omega) σ z) (joined_connected (F.split σ z))
  exact h.trans (Nat.mul_le_mul_left _ (truncation ..))

/-- Arbitrary finite original depth. The simultaneous success event
includes a bound on the actual preprocessing path, the consistency of
all promised queries, and a size-bounded 5-spanner on connected inputs. -/
theorem no_timely_five (A C d : ℕ) :
    ∃ N : ℕ, ∀ t ≥ N, ∀ p k y : ℕ, ∀ s : Scheme (t^2) y 0,
      p ≤ A*t*(1+Nat.clog 2 (t^2))^d →
      k ≤ A*(t^2+t^3)*(1+Nat.clog 2 (t^2))^d →
      ¬ ∀ I : Input (t^2), DenseBand I → (∀ x z, Reach I.graph x z) →
        s.coins.card ≤ C*(timelyFive s I p k).card := by
  obtain ⟨N,g⟩ := Exposure.eventual_polylog ((512*C*A)^2) (d*2)
  refine ⟨N+32*C+16,fun t ht p k y s hp hk good => ?_⟩
  let L := (1+Nat.clog 2 (t^2))^d
  have tp : 1 ≤ t := by omega
  have tsq : t ≤ t^2 := by nlinarith
  have h : (512*C*A*L)^2 ≤ t^2 := by
    unfold L
    rw [mul_pow,← pow_mul]
    exact g _ (by omega)
  have l : 512*C*A*L ≤ t := by nlinarith
  have small : 128*C*k ≤ (t^2)^2 := by
    calc
      _ ≤ 128*C*(A*(t^2+t^3)*L) := Nat.mul_le_mul_left _ hk
      _ ≤ 512*C*A*L*t^3 := by
        have a : t^2 ≤ t^3 := by rw [pow_succ t 2];simpa using Nat.mul_le_mul_left (t^2) tp
        linarith [Nat.mul_le_mul_left (128*C*A*L) a,Nat.zero_le (C*A*L*t^3)]
      _ ≤ t*t^3 := Nat.mul_le_mul_right _ l
      _ = _ := by ring
  have u := connected_linear s (by omega) small good
  have v : 2*(192*C*p) ≤ t^2 := by
    calc
      _ ≤ 2*(192*C*(A*t*L)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hp)
      _ ≤ 512*C*A*L*t := by linarith [Nat.zero_le (C*A*L*t)]
      _ ≤ t^2 := by rw [sq];exact Nat.mul_le_mul_right _ l
  omega

end Spanning.Lower
