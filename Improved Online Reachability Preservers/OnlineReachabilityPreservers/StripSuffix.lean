import OnlineReachabilityPreservers.StripCount

/-! Suffixes ending just below the quadratic path budget. This
estimate is independent of the successes at small path budgets. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Strip
open Finset
open scoped Classical
variable {k n m a l : ℕ}

noncomputable def window (k n a l : ℕ) :=
  (Ioc a (a+l)).filter fun j => Box k n (2^j)

theorem split (k n a l : ℕ) :
    (scales k n (a+l)).card = (scales k n a).card+(window k n a l).card := by
  have eq : scales k n (a+l) = scales k n a ∪ window k n a l := by
    ext i
    simp only [scales,window,mem_filter,mem_union,mem_Ioc,mem_range]
    by_cases ok : Box k n (2^i) <;> simp [ok]
    omega
  have dis : Disjoint (scales k n a) (window k n a l) := by
    apply disjoint_left.mpr
    intro i hi h
    simp only [scales,window,mem_filter,mem_Ioc,mem_range] at hi h
    omega
  rw [eq,card_union_of_disjoint dis]

theorem interval (lo : 6 ≤ k) (hi : k ≤ 8) (hn : 2^m ≤ n)
    (upper : n ≤ 2^(m+1)) (start : m ≤ 2*a+1) (endpt : a+l+4 ≤ 2*m) :
    63*l ≤ 512+32*(2*m-(a+l))+95*(window k n a l).card := by
  have room : 16*2^(a+l) ≤ n^2 := by
    apply le_trans _ (Nat.pow_le_pow_left hn 2)
    rw [show (16:ℕ)=2^4 by decide,← pow_add,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨rows,ss,ok,_,_,long⟩ := localOrderExtremal_isDense n (2^(a+l)) k true
    ((by positivity : 0 < 2^m).trans_le hn) (by positivity)
  have high := account lo hi hn upper (by omega) start l room rows ss ok
  have c := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left long 96)).trans high
  rw [← pow_mul,← pow_add,split k n a l] at c
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp c
  omega

/-- Even when the start is above the previously known narrow range, a
suffix of length at least 512 ending at 2m−4 has 65 percent coverage. -/
theorem suffix (lo : 6 ≤ k) (hi : k ≤ 8) (hn : 2^m ≤ n)
    (upper : n ≤ 2^(m+1)) (start : m ≤ 2*a+1) (endpt : a+l+4 = 2*m)
    (many : 512 ≤ l) : 65*l ≤ 100*(window k n a l).card := by
  have := interval lo hi hn upper start endpt.le
  omega

end OnlineReachabilityPreservers.Strip
