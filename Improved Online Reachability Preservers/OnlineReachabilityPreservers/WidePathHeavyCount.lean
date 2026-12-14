import OnlineReachabilityPreservers.WidePathHeavyGrowth
import OnlineReachabilityPreservers.WidePathHeavySeed

/-! Simultaneous starting-average cleaning in the path-heavy
intermediate range, for every sufficiently large vertex count. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Above
open Finset

theorem count :
    ∃ C : ℕ, ∀ {s n k : ℕ}, 4 ≤ k → 3 ≤ s → 2^(400*s) ≤ n → n ≤ 2^(400*s+401) →
      25*s ≤ C+6*(scales n (2^(532*s)) k).card := by
  obtain ⟨D,bound⟩ := growth
  refine ⟨D+21,?_⟩
  intro s n k four pos low up
  obtain ⟨rows,ok,tall⟩ := seed pos low up k
  have high := bound four (by omega) low up (by positivity) le_rfl rows ok
  have h := Nat.pow_le_pow_left tall 7
  rw [mul_pow,← pow_mul] at h
  have e := h.trans (Nat.mul_le_mul_left _ high)
  rw [show (8:ℕ)^7 = 2^21 by decide,← pow_mul 2 (532*s),← pow_add,← pow_add] at e
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp e
  omega

/-- For each fixed vertex count and cutoff in range, obtain many closed
intervals with the property at *every* integer pair in the rectangle.
Each pair uses its own exact maxima and its own starting averages. -/
theorem many :
    ∃ S : ℕ, ∀ {s v k : ℕ}, S ≤ s → 4 ≤ k → 2^(400*s+1) ≤ v → v ≤ 2^(400*s+401) →
      ∃ J : Finset ℕ, 4*s ≤ J.card ∧ ∀ j ∈ J, ∀ u t : ℕ,
        v ≤ u → 128*u ≤ 129*v → 2^j ≤ t → t ≤ 2^(j+1) →
        u < t ∧ t^3 < u^4 ∧ At u t k := by
  obtain ⟨C,score⟩ := count
  refine ⟨C+3,?_⟩
  intro s v k pos four low up
  let n := (64*v)/65
  have vn : 1024 ≤ v :=
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 10 ≤ 400*s+1)).trans low
  have left : 2^(400*s) ≤ n := by
    rw [pow_succ] at low
    unfold n
    omega
  have right : n ≤ 2^(400*s+401) := by unfold n;omega
  have total := score four (by omega) left right
  refine ⟨scales n (2^(532*s)) k,by omega,?_⟩
  intro j hj u t lu hu lt ht
  obtain ⟨lo,high,good⟩ := mem.mp hj
  have a : 257*n ≤ 256*u := by unfold n; omega
  have b : 32*u ≤ 33*n := by unfold n; omega
  refine ⟨by omega,?_,good u t a b lt ht⟩
  apply lt_of_le_of_lt (Nat.pow_le_pow_left (ht.trans high) 3)
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_left (low.trans lu) 4)
  rw [show (4:ℕ)=2^2 by decide,← pow_add,← pow_mul,← pow_mul]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

/-- Above a single absolute threshold, the number of whole successful
dyadic intervals above v and below v^(4/3) is at least log₂(v)/101,
using the integer logarithm. The guarantee holds for each k separately. -/
theorem logarithmic :
    ∃ V : ℕ, ∀ {v k : ℕ}, V ≤ v → 4 ≤ k →
      ∃ J : Finset ℕ, Nat.log 2 v ≤ 101*J.card ∧
        ∀ j ∈ J, ∀ u t : ℕ, v ≤ u → 128*u ≤ 129*v → 2^j ≤ t → t ≤ 2^(j+1) →
          u < t ∧ t^3 < u^4 ∧ At u t k := by
  obtain ⟨S,boxes⟩ := many
  refine ⟨2^(400*(S+101)+1),?_⟩
  intro v k big four
  have pv := (Nat.pow_pos (by decide : 0<2)).trans_le big
  have h := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (big.trans_lt (Nat.lt_pow_succ_log_self (by decide : 1<2) v))
  let s := (Nat.log 2 v-1)/400
  have lo : 2^(400*s+1) ≤ v :=
    (Nat.pow_le_pow_right (by decide) (by unfold s;omega : 400*s+1 ≤ Nat.log 2 v)).trans
      (Nat.pow_log_le_self _ pv.ne')
  have hi : v ≤ 2^(400*s+401) :=
    (Nat.lt_pow_succ_log_self (by decide : 1<2) v).le.trans
      (Nat.pow_le_pow_right (by decide) (by unfold s;omega))
  obtain ⟨J,card,all⟩ := boxes (by unfold s;omega) four lo hi
  exact ⟨J,by unfold s at card;omega,all⟩

end OnlineReachabilityPreservers.Above
