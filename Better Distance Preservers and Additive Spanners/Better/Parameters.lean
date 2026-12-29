import Better.Overlay
namespace Better.Layers

theorem scale {k n p : ℕ} (hk : 0 < k) (hn : n = 2^(2*k)) (hp : p ≤ n^2) :
    ∃ t l : ℕ, 0 < t ∧ 0 < l ∧ l+1 ≤ 2^t ∧ (l+1)*2^t = n ∧
      p ≤ 4*(2^t)^2 ∧ (2^t)^2 ≤ max n p := by
  let ok := fun t : ℕ => k ≤ t ∧ p ≤ 4*(2^t)^2
  have eq (t : ℕ) : 4*(2^t)^2 = (2^(t+1))^2 := by rw [pow_succ]; ring
  have hi : ok (2*k-1) := by
    refine ⟨by omega,?_⟩
    rw [eq,show 2*k-1+1 = 2*k by omega,← hn]
    exact hp
  have ex := Exists.intro _ hi
  let t := Nat.find ex
  have ht : ok t := Nat.find_spec ex
  have ub : t ≤ 2*k-1 := Nat.find_min' ex hi
  have lo := ht.1
  let b := 2*k-t
  have hb : 1 ≤ b := by unfold b; omega
  have bc : b ≤ t := by unfold b; omega
  have low : 2 ≤ 2^b := (show 2 ≤ (2:ℕ)^1 by decide).trans (Nat.pow_le_pow_right (by decide) hb)
  refine ⟨t,2^b-1,by omega,by omega,?_,?_,ht.2,?_⟩
  · rw [Nat.sub_add_cancel (by omega : 1 ≤ 2^b)]
    exact Nat.pow_le_pow_right (by decide) bc
  · rw [Nat.sub_add_cancel (by omega : 1 ≤ 2^b),hn]
    exact Nat.pow_sub_mul_pow 2 (by omega : t ≤ 2*k)
  · by_cases e : t = k
    · rw [e,← pow_mul, Nat.mul_comm k 2,← hn]
      exact le_max_left _ _
    have prev : ¬ok (t-1) := Nat.find_min ex (show t-1 < t by omega)
    apply le_trans _ (le_max_right n p)
    by_contra! h
    apply prev
    refine ⟨by omega,?_⟩
    rw [eq, Nat.sub_add_cancel (by omega : 1 ≤ t)]
    exact h.le

theorem large_count {n p m q l : ℕ} (hn : 0 < n) (hp : 0 < p)
    (regime : n ≤ p^2) (hl : 0 < l) (size : (l+1)*q = n)
    (pupper : p ≤ 4*q^2) (qupper : q^2 ≤ max n p) (cnt : min p (q^2)*l ≤ m) :
    min (n^2 + n*p^2) (n^2*p) ≤ 128*m^2 := by
  have h : p ≤ 4*min p (q^2) := by omega
  have np : n*p ≤ 8*m*q := by
    calc
      _ = (l+1)*p*q := by rw [← size]; ring
      _ ≤ (2*l)*(4*min p (q^2))*q :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) h)
      _ = 8*(min p (q^2)*l)*q := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cnt)
  have ss : n^2*p^2 ≤ 64*m^2*max n p := by
    calc
      _ = (n*p)^2 := by ring
      _ ≤ (8*m*q)^2 := Nat.pow_le_pow_left np _
      _ = 64*m^2*q^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ qupper
  rcases le_total p n with le|le
  · rw [max_eq_left le] at ss
    have hnp : n*p^2 ≤ 64*m^2 := by
      apply Nat.le_of_mul_le_mul_right _ hn
      exact le_trans (by ring_nf; exact le_rfl) ss
    apply le_trans (min_le_left _ _)
    have nn := Nat.mul_le_mul_left n regime
    nlinarith
  · rw [max_eq_right le] at ss
    have hnp : n^2*p ≤ 64*m^2 := by
      apply Nat.le_of_mul_le_mul_right _ hp
      exact le_trans (by ring_nf; exact le_rfl) ss
    exact (min_le_right _ _).trans (hnp.trans (Nat.mul_le_mul_right _ (by decide)))

theorem small_count {n p m : ℕ} (hn : 2 ≤ n) (hp : 0 < p) (regime : p^2 < n)
    (cnt : min p (1^2)*(n-1) ≤ m) :
    min (n^2 + n*p^2) (n^2*p) ≤ 128*m^2 := by
  have cm : n ≤ 2*m := by rw [one_pow,min_eq_right hp,one_mul] at cnt; omega
  have nn := Nat.mul_le_mul_left n regime.le
  have sq := Nat.pow_le_pow_left cm 2
  apply le_trans (min_le_left _ _)
  nlinarith
end Better.Layers
