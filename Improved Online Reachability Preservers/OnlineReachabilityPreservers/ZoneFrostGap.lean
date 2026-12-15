import OnlineReachabilityPreservers.ZoneFrostPack

/-! Reserve a band of consecutive unused scales. It separates the scores still within one base cell from those admitting a sparse coarse grid. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.RankMesh
open WindowPair Finset
variable {p q T L G : ℕ} {s u : Finset (Fin p)} {a : Fin q → Fin p → ℕ} {b : Fin p → ℕ}
def span (q T : ℕ) := 2^q*T
def pad (q T : ℕ) := (q+1)*span q T
def factor (q : ℕ) := (q+1)*2^q+1
def power (q T : ℕ) := T^(2^q-1)

theorem missing (d : Fin q → ℕ) (base D : ℕ) :
    ∃ r : Fin (q+1), ∀ j, base+r.val*D ≤ d j → base+r.val*D+D ≤ d j := by
  by_contra! bad
  choose f lo hi using bad
  have different (i j : Fin (q+1)) (lt : i < j) : f i ≠ f j := by
    have a := hi i
    have b := lo j
    have up := Nat.mul_le_mul_right D (show i.val+1 ≤ j.val from lt)
    rw [add_mul,one_mul] at up
    intro e
    rw [e] at a
    omega
  have inj : Function.Injective f := by
    intro i j eq
    rcases lt_trichotomy i j with l|e|r
    · exact (different i j l eq).elim
    · exact e
    exact (different j i r eq.symm).elim
  have := Fintype.card_le_of_injective f inj
  simp at this

theorem expanded (ht : 0 < T) {i j h d : ℕ}
    (small : h-pad q T-d < RankPrefix.room T i j) :
    h-d < RankPrefix.room (factor q*T) i j := by
  unfold RankPrefix.room at *
  by_cases ij : j < i
  case neg => simp [ij] at small
  simp only [ite_eq_left ij] at *
  have upper : pad q T + T^(2^j) ≤ (factor q*T)^(2^j) := by
    have le := Nat.pow_le_pow_right (show 0 < factor q by unfold factor;omega) (show 1 ≤ 2^j from Nat.two_pow_pos j)
    rw [pow_one] at le
    rw [mul_pow]
    apply le_trans _ (Nat.mul_le_mul_right _ le)
    unfold factor pad span
    rw [← mul_assoc,add_mul ((q+1)*2^q) 1,one_mul]
    have base : T ≤ T^(2^j) := by simpa using Nat.pow_le_pow_right ht (show 1 ≤ 2^j from Nat.two_pow_pos j)
    exact Nat.add_le_add (Nat.mul_le_mul_left _ base) le_rfl
  omega

theorem shield (q T : ℕ) : power q T ≤ 2^span q T := by
  have step := Nat.lt_two_pow_self (n:=T)
  unfold power span
  exact (Nat.pow_le_pow_left step.le _).trans (by
    rw [← pow_mul,mul_comm]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.sub_le ..)))

end OnlineReachabilityPreservers.RankMesh
