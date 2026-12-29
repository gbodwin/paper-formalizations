import Directed.MakeRelease
namespace Directed.Maker

def lower (n : ℕ) : Set ℝ :=
  {x | ∃ a b : ℕ, 0 < b ∧ 2^a ≤ n^b ∧ x = (a:ℝ)/b}

/-- Base two logarithm via its rational lower cut. -/
noncomputable def logTwo (n : ℕ) := sSup (lower n)

theorem upper {n p q : ℕ} (hq : 0 < q) (h : n^q ≤ 2^p) :
    ∀ x ∈ lower n, x ≤ (p:ℝ)/q := by
  rintro x ⟨a,b,hb,e,rfl⟩
  have f : 2^(a*q) ≤ (2:ℕ)^(p*b) := calc
    _ = (2^a)^q := pow_mul .. 
    _ ≤ (n^b)^q := Nat.pow_le_pow_left e _
    _ = (n^q)^b := by rw [← pow_mul,← pow_mul,Nat.mul_comm b]
    _ ≤ _ := by rw [pow_mul]; exact Nat.pow_le_pow_left h _
  have g : a*q ≤ p*b := le_of_not_gt fun t => f.not_gt (Nat.pow_lt_pow_right (by decide) t)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast g

theorem bounded (n : ℕ) : BddAbove (lower n) := by
  obtain ⟨p,hp⟩ := pow_unbounded_of_one_lt n (by decide : (1:ℕ)<2)
  exact ⟨(p:ℝ)/(↑(1:ℕ):ℝ),fun _ hx => upper (n:=n) (q:=1) (p:=p) (by decide) (by simpa using hp.le) _ hx⟩

theorem log_spec {n : ℕ} (hn : 0 < n) (a b : ℕ) :
    logTwo n*b < (a:ℝ) ↔ n^b < 2^a := by
  by_cases bz : b=0
  · subst b
    rw [Nat.cast_zero,mul_zero,pow_zero]
    rw [← Nat.cast_zero (R:=ℝ),Nat.cast_lt,← pow_zero (2:ℕ),Nat.pow_lt_pow_iff_right (by decide : 1 < 2)]
  have hb := Nat.pos_of_ne_zero bz
  constructor
  · intro e
    by_contra! no
    have hh : (a:ℝ)/b ≤ logTwo n := le_csSup (bounded n) ⟨a,b,hb,no,rfl⟩
    exact e.not_ge ((div_le_iff₀ (by positivity)).mp hh)
  intro h
  have ha : 0 < a := by
    by_contra! no
    have e : a=0 := by omega
    rw [e,pow_zero] at h
    exact (Nat.not_lt.mpr (Nat.one_le_pow _ _ hn)) h
  have hr : (1:ℝ) < (2:ℝ)^a/(n:ℝ)^b := by
    rw [one_lt_div (by positivity)]; exact_mod_cast h
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (2:ℝ) hr
  have hkp : 0 < k := by
    by_contra! e
    have e' : k=0 := by omega
    rw [e',pow_zero] at hk; norm_num at hk
  rw [div_pow,← pow_mul,← pow_mul,lt_div_iff₀ (by positivity)] at hk
  have hh : 2*n^(b*k) < 2^(a*k) := by exact_mod_cast hk
  have ht : 1 ≤ a*k := Nat.mul_pos ha hkp
  have he : n^(b*k) ≤ 2^(a*k-1) := by
    apply le_of_mul_le_mul_left _ (show 0 < (2:ℕ) by decide)
    rw [← pow_succ',Nat.sub_add_cancel ht]; exact hh.le
  have bound : logTwo n ≤ ((a*k-1:ℕ):ℝ)/(b*k:ℕ) :=
    Real.sSup_le (upper (Nat.mul_pos hb hkp) he) (by positivity)
  rw [← lt_div_iff₀ (by positivity : (0:ℝ)<b)]
  apply bound.trans_lt
  rw [Nat.cast_sub ht,Nat.cast_mul,Nat.cast_mul,Nat.cast_one,div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith [show (0:ℝ)<b by positivity]

theorem log_pos {n : ℕ} (hn : 2 ≤ n) : 0 < logTwo n := by
  have e : (1:ℝ)/1 ≤ logTwo n := le_csSup (bounded n) ⟨1,1,by decide,by simpa using hn,by simp⟩
  linarith
end Directed.Maker
