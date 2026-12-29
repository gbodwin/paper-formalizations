import PolynomialVFT.SwapPackets

namespace PolynomialVFT.Conditional
variable {q n a : ℕ}

/-- Integer test for a coefficient of 4a. The one-block case needs no comparison. -/
abbrev eligible (q n a : ℕ) : Prop := n = q ∨
    (55^(Nat.clog q n-1))^a*n^2 ≤ (Nat.clog q n)^(4*a*Nat.clog q n)

/-- Search positive candidates through t+1. At each step the last index is
the default if all earlier comparisons failed. -/
def seek (q n : ℕ) : ℕ → ℕ
  | 0 => 1
  | t+1 => let j := seek q n t
           if eligible q n j then j else t+2

theorem seek_spec (q n t : ℕ) :
    1 ≤ seek q n t ∧ seek q n t ≤ t+1 ∧
    ∀ a, 1 ≤ a → a ≤ t+1 → eligible q n a →
      eligible q n (seek q n t) ∧ seek q n t ≤ a := by
  induction t with
  | zero =>
    rw [seek]
    refine ⟨le_rfl,le_rfl,?_⟩
    intro a ha hb he
    obtain rfl : a = 1 := by omega
    exact ⟨he,le_rfl⟩
  | succ t ih =>
    rw [seek]
    obtain ⟨hl,hu,h⟩ := ih
    split
    · rename_i he
      refine ⟨hl,by omega,?_⟩
      intro a ha _ hg
      by_cases hh : a ≤ t+1
      · exact h a ha hh hg
      · exact ⟨he,by omega⟩
    · rename_i he
      refine ⟨by omega,le_rfl,?_⟩
      intro a ha hb hg
      by_cases hh : a ≤ t+1
      · exact False.elim (he (h a ha hh hg).1)
      · obtain rfl : a = t+2 := by omega
        exact ⟨hg,le_rfl⟩

def pick (q n : ℕ) := seek q n (2*Nat.clog 2 q-1)

theorem pick_spec (hq : 5 ≤ q) (hn : q ≤ n) :
    1 ≤ pick q n ∧ pick q n ≤ 2*Nat.clog 2 q ∧ eligible q n (pick q n) ∧
    ∀ a, 1 ≤ a → eligible q n a → pick q n ≤ a := by
  have hr := Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < q)
  obtain ⟨hl,hu,hh⟩ := seek_spec q n (2*Nat.clog 2 q-1)
  have he : eligible q n (2*Nat.clog 2 q) := by
    rcases hn.eq_or_lt with rfl|ht
    · exact Or.inl rfl
    have hd : 1 < Nat.clog q n := by
      rw [Nat.lt_clog_iff_pow_lt (by omega),pow_one]
      exact ht
    exact Or.inr (logarithmic_scale hd (Nat.le_pow_clog (by omega) _))
  unfold pick
  refine ⟨hl,by omega,(hh _ (by omega) (by omega) he).1,?_⟩
  intro a ha hg
  by_cases h : a ≤ 2*Nat.clog 2 q
  · exact (hh a ha (by omega) hg).2
  · omega

theorem eligible_pass (hq : 5 ≤ q) (hn : q ≤ n) (he : eligible q n a) :
    passes q n (Nat.clog q n-1) (4*a*q) (4*a*Nat.clog q n+1) := by
  rcases hn.eq_or_lt with rfl|hh
  · have he : active q q = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro z hz
      obtain ⟨hx,hy,_⟩ := (fresh_spec q).1 z hz
      simp [Nat.div_eq_of_lt hx,Nat.div_eq_of_lt hy]
    unfold passes
    rw [he,total,mul_zero]
    positivity
  · have hd : 1 < Nat.clog q n := by
      rw [Nat.lt_clog_iff_pow_lt (by omega),pow_one]
      exact hh
    exact quartet_capacity (by omega) hd (he.resolve_left hh.ne')

theorem coefficient (hq : 5 ≤ q) (hn : q ≤ n) (ha : 1 ≤ a)
    (hd : 5 ≤ Nat.clog q n) (hs : q ≤ (Nat.clog q n)^a) :
    pick q n ≤ a :=
  (pick_spec hq hn).2.2.2 a ha (Or.inr (scalable hd hs (Nat.le_pow_clog (by omega) _)))

theorem all_powers (hq : 5 ≤ q) (hn : q ≤ n) (ha : 1 ≤ a) (hs : q ≤ (Nat.clog q n)^a) :
    pick q n ≤ 4*a := by
  by_cases hd : 5 ≤ Nat.clog q n
  · exact (coefficient hq hn ha hd hs).trans (by omega)
  have h : Nat.clog 2 q ≤ 2*a := by
    apply Nat.clog_le_of_le_pow
    rw [pow_mul]
    exact hs.trans (Nat.pow_le_pow_left (by omega) a)
  exact (pick_spec hq hn).2.1.trans (by omega)

end PolynomialVFT.Conditional
