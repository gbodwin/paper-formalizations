import LightEFTSpanners.CorrectedDistanceWidths

/-! Fixed-fuel Euclidean normalization for charged rational instructions.
The price model counts binary arithmetic in a width-bounded RAM.
One division with remainder on at most W bits costs W² units. -/
namespace LightEFTSpanners.Raw.Binary

/-- Return the gcd and the actual number of division steps. -/
def euclid : ℕ → ℕ → ℕ → ℕ × ℕ :=
  Nat.rec (fun _ b => (b,0)) (fun _ tail a b =>
    if a = 0 then (b,0) else
      let r := tail (b%a) a
      (r.1,r.2+1))

theorem euclid_succ (k a b : ℕ) :
    euclid (k+1) a b = if a = 0 then (b,0) else
      let r := euclid k (b%a) a
      (r.1,r.2+1) := rfl

theorem half_mod (a c : ℕ) (hc : 0 < c) (h : c < a) : 2*(a%c) ≤ a := by
  by_cases hhalf : 2*c ≤ a
  · have := Nat.mod_lt a hc
    omega
  · rw [Nat.mod_eq_sub_mod h.le,Nat.mod_eq_of_lt (by omega : a-c < c)]
    omega

/-- All intermediate arguments remain below 2^W. -/
inductive Bounded (W : ℕ) : ℕ → ℕ → ℕ → Prop
  | done (b : ℕ) (hb : b < 2^W) : Bounded W 0 b 0
  | step (a b k : ℕ) (ha : 0 < a) (ha' : a < 2^W) (hb : b < 2^W)
      (rest : Bounded W (b%a) a k) : Bounded W a b (k+1)

theorem euclid_bound (W w a b : ℕ) (hw : w ≤ W) (ha : a < 2^w) (hb : b < 2^W) :
    let r := euclid (2*w) a b
    r.1 = Nat.gcd a b ∧ r.2 ≤ 2*w ∧ Bounded W a b r.2 := by
  induction w generalizing a b with
  | zero =>
    have : a = 0 := by simpa using ha
    subst a
    exact ⟨(Nat.gcd_zero_left _).symm,le_rfl,.done _ hb⟩
  | succ w ih =>
    have ha' := ha.trans_le (Nat.pow_le_pow_right (by decide) hw)
    rw [Nat.mul_succ,euclid_succ]
    by_cases hz : a = 0
    · subst a
      simp only [ite_true, Nat.gcd_zero_left]
      exact ⟨trivial,Nat.zero_le _,.done _ hb⟩
    have hp := Nat.pos_of_ne_zero hz
    have hc := Nat.mod_lt b hp
    rw [ite_eq_right hz, euclid_succ, Nat.gcd_rec a b]
    by_cases h : b%a = 0
    · rw [h,ite_eq_left rfl,Nat.gcd_zero_left]
      exact ⟨rfl,by dsimp; omega,.step _ _ _ hp ha' hb (h.symm ▸ Bounded.done _ ha')⟩
    have hc' := Nat.pos_of_ne_zero h
    have hhalf := half_mod a _ hc' hc
    rw [pow_succ] at ha
    obtain ⟨hg,hk,ht⟩ := ih (a%(b%a)) (b%a) (by omega) (by omega) (hc.trans ha')
    rw [ite_eq_right h,Nat.gcd_rec (b%a) a]
    exact ⟨hg,Nat.succ_le_succ (Nat.succ_le_succ hk),
      .step _ _ _ hp ha' hb (.step _ _ _ hc' (hc.trans ha') ha' ht)⟩

end LightEFTSpanners.Raw.Binary
