import OnlineReachabilityPreservers.FallingCount

/-! A fixed band of path budgets, while the vertex budget doubles.
A successful index works for every integer p in the band. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Falling
open Finset
open scoped Classical
variable {k a q l n p : ℕ}

def Band (k n low high : ℕ) : Prop :=
  ∀ p : ℕ, low ≤ p → p ≤ high → Strip.Box k n p

theorem room (hq : q ≤ 2^(2*a+1)) (small : p ≤ 145*q) {i : ℕ} (pos : 1 ≤ i) :
    16*p ≤ (2^(a+6+i))^2 := by
  calc
    _ ≤ 2^13 * 2^(2*a+1) := by omega
    _ ≤ _ := by
      rw [← pow_add,← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)

noncomputable def fixed (k a q l : ℕ) :=
  (Ioc 0 l).filter fun i => Band k (2^(a+6+i)) (2*q) (145*q)

theorem vertical (lo : 6 ≤ k) (hi : k ≤ 8)
    (lower : 2^(2*a) ≤ q) (upper : q ≤ 2^(2*a+1)) (stop : l+3 ≤ 3*a) :
    15*l ≤ 480+47*(fixed k a q l).card := by
  have inc : wins k (a+6) (fun _ => q) l ⊆ fixed k a q l := by
    intro i m
    obtain ⟨inside,good⟩ := mem_filter.mp m
    refine mem_filter.mpr ⟨inside,fun p hp cap => ?_⟩
    exact good p (by simpa using hp) cap (room upper cap (mem_Ioc.mp inside).1)
  have high := count (a:=a+6) (Q:=fun _ => q) (R:=0) lo hi lower
    (fun _ _ => (by positivity : 0 < 2^(2*a)).trans_le lower)
    (fun _ _ => by simp) upper (by omega) (by omega : a+6+l ≤ 2*(2*a+1)+1)
  have := card_le_card inc
  omega

theorem three_tenths (lo : 6 ≤ k) (hi : k ≤ 8)
    (lower : 2^(2*a) ≤ q) (upper : q ≤ 2^(2*a+1)) (stop : l+3 ≤ 3*a)
    (many : 570 ≤ l) : 3*l ≤ 10*(fixed k a q l).card := by
  have h := vertical lo hi lower upper stop
  omega

end OnlineReachabilityPreservers.Falling
