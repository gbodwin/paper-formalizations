import ReachabilityPreservers.Production
namespace ReachabilityPreservers.Run
/-- A signed rational representation with each magnitude at most 2^b. -/
def Width (b : ℕ) (x : ℚ) :=
  ∃ p q : ℤ, p.natAbs ≤ 2^b ∧ q.natAbs ≤ 2^b ∧ q ≠ 0 ∧ x = (p:ℚ)/q

def inc (b : ℕ) := b+b+1
theorem inc_le (b : ℕ) : b ≤ inc b := by unfold inc;omega
theorem inc_mono {b c : ℕ} (h : b ≤ c) : inc b ≤ inc c := by unfold inc;omega

namespace Width
variable {b c : ℕ} {x y : ℚ}
theorem mono (u : Width b x) (h : b ≤ c) : Width c x := by
  obtain ⟨p,q,a,d,l,e⟩ := u
  have k := Nat.pow_le_pow_right (n := 2) (by decide) h
  exact ⟨p,q,a.trans k,d.trans k,l,e⟩

theorem advance (u : Width b x) : Width (inc b) x := u.mono (inc_le b)

theorem zero (b) : Width b 0 :=
  ⟨0,1,by simp,by simp only [Int.natAbs_one];exact Nat.one_le_iff_ne_zero.mpr (by positivity),by decide,by simp⟩

theorem one (b) : Width b 1 := by
  have h : 1 ≤ 2^b := by exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  exact ⟨1,1,by simpa,by simpa,by decide,by simp⟩

theorem neg (u : Width b x) : Width b (-x) := by
  obtain ⟨p,q,a,d,l,rfl⟩ := u
  exact ⟨-p,q,by simpa using a,d,l,by simp [neg_div]⟩

theorem inv (u : Width b x) : Width b x⁻¹ := by
  obtain ⟨p,q,a,d,l,rfl⟩ := u
  by_cases m : p = 0
  · simpa [m] using zero b
  exact ⟨q,p,d,a,m,by simp⟩

theorem mul (u : Width b x) (v : Width b y) : Width (inc b) (x*y) := by
  obtain ⟨p,q,a,d,l,rfl⟩ := u
  obtain ⟨r,s,f,g,n,rfl⟩ := v
  have h : 2^b*2^b ≤ 2^inc b := by
    rw [← pow_add];exact Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  exact ⟨p*r,q*s,by rw [Int.natAbs_mul];exact (Nat.mul_le_mul a f).trans h,
    by rw [Int.natAbs_mul];exact (Nat.mul_le_mul d g).trans h,mul_ne_zero l n,
    by simp [div_mul_div_comm]⟩

theorem div (u : Width b x) (v : Width b y) : Width (inc b) (x/y) := by
  rw [div_eq_mul_inv];exact u.mul v.inv

theorem add (u : Width b x) (v : Width b y) : Width (inc b) (x+y) := by
  obtain ⟨p,q,a,d,l,rfl⟩ := u
  obtain ⟨r,s,f,g,n,rfl⟩ := v
  have h : 2^inc b = 2^b*2^b + 2^b*2^b := by rw [inc,pow_succ,pow_add,mul_two]
  refine ⟨p*s+r*q,q*s,?_,?_,mul_ne_zero l n,?_⟩
  · rw [h];apply (Int.natAbs_add_le _ _).trans
    rw [Int.natAbs_mul,Int.natAbs_mul]
    exact Nat.add_le_add (Nat.mul_le_mul a g) (Nat.mul_le_mul f d)
  · rw [h,Int.natAbs_mul]
    exact (Nat.mul_le_mul d g).trans (Nat.le_add_right _ _)
  have l' : (q:ℚ) ≠ 0 := by exact_mod_cast l
  have n' : (s:ℚ) ≠ 0 := by exact_mod_cast n
  push_cast
  field_simp

def measure (r : ℚ) := bits (max r.num.natAbs r.den)
theorem measured (r : ℚ) : Width (measure r) r := by
  have h : max r.num.natAbs r.den < 2^measure r := Nat.lt_pow_succ_log_self (by decide) _
  exact ⟨r.num,r.den,(le_max_left _ _).trans h.le,
    by simpa using (le_max_right _ _).trans h.le,by exact_mod_cast r.den_ne_zero,
    by simpa using r.num_div_den.symm⟩
end Width
end ReachabilityPreservers.Run
