import OnlineReachabilityPreservers.FallingMiddle

/-! The counted rectangles lie strictly between two prior power
conditions, including at both endpoints of each budget interval. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Falling
open Finset
open scoped Classical
variable {k s i n p N P : ℕ}

theorem interior (large : 5 ≤ s) (start : 26*s < i) (stop : i ≤ 79*s)
    (low : 4*paths (100*s) i ≤ p) (high : p ≤ 145*paths (100*s) i)
    (nlo : 2*2^(100*s+6+i) ≤ N) (nhi : N ≤ 4*2^(100*s+6+i))
    (plo : 2*p ≤ P) (phi : P ≤ 4*p) :
    N^2 < P^3 ∧ P^18 < N^25 := by
  have a : 2^(100*s+7+i) ≤ N := by
    rwa [show 100*s+7+i = 100*s+6+i+1 by omega,pow_succ']
  have b : N ≤ 2^(100*s+8+i) := by
    rwa [show 100*s+8+i = 2+(100*s+6+i) by omega,pow_add]
  have c : 2^(3+(2*(100*s)-i)) ≤ P := by
    rw [pow_add]
    unfold paths at low
    omega
  have d : P ≤ 2^(10+(2*(100*s)-i)) := by
    rw [pow_add]
    unfold paths at high
    omega
  constructor
  · apply lt_of_le_of_lt (Nat.pow_le_pow_left b 2)
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_left c 3)
    rw [← pow_mul,← pow_mul]
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr (by omega)
  apply lt_of_le_of_lt (Nat.pow_le_pow_left d 18)
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_left a 25)
  rw [← pow_mul,← pow_mul]
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr (by omega)

theorem rectangles (lo : 6 ≤ k) (hi : k ≤ 8) (large : 5 ≤ s) :
    ∃ S ⊆ Ioc (26*s) (79*s), 12*s ≤ S.card ∧
      ∀ i ∈ S, let n := 2^(100*s+6+i)
               let q := 2^(200*s-i)
               0 < q ∧ n*q = 2^(300*s+6) ∧
               ∀ p : ℕ, 4*q ≤ p → p ≤ 145*q →
                 Strip.Box k n p ∧
                 ∀ N P : ℕ, 2*n ≤ N → N ≤ 4*n → 2*p ≤ P → P ≤ 4*p →
                   N^2 < P^3 ∧ P^18 < N^25 := by
  refine ⟨middle k s, filter_subset ..,twelve lo hi large,?_⟩
  intro i m
  obtain ⟨h,ok⟩ := mem_filter.mp m
  obtain ⟨start,stop⟩ := mem_Ioc.mp h
  dsimp only
  have eq : 2^(200*s-i) = paths (100*s) i := by unfold paths; rw [show 2*(100*s)=200*s by omega]
  rw [eq]
  refine ⟨by unfold paths; positivity,?_,fun p low high => ⟨ok p low high,?_⟩⟩
  · rw [product (by omega : i ≤ 2*(100*s)),show 3*(100*s)=300*s by omega]
  exact fun _ _ => interior large start stop low high

end OnlineReachabilityPreservers.Falling
