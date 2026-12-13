import OnlineReachabilityPreservers.WindowPairOffset

/-! At one coarse width, the missing offsets occupy at most t fine scales. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.WindowPair
open Finset
variable {p L g m c t : ℕ} {s u : Finset (Fin p)} {a b : Fin p → ℕ}

theorem far {i : Fin p} {e : ℕ} (hi : b i / L < 2^(e+t))
    (jump : a i / (L * 2^e) + 2 ≤ b i / (L * 2^e)) :
    ∃ j ∈ Ico e (e+t), a i/L + 2^j ≤ b i/L ∧ b i/L < a i/L + 2*2^j := by
  simp only [← Nat.div_div_eq_div_mul] at jump
  let d := b i/L - a i/L
  have low : 2^e ≤ d := by
    have h := (Nat.le_div_iff_mul_le (by positivity : 0 < 2^e)).mp jump
    rw [add_mul] at h
    have w := Nat.lt_mul_div_succ (a i/L) (show 0 < 2^e by positivity)
    rw [mul_add,mul_one,mul_comm (2^e)] at w
    unfold d
    omega
  have pos : 0 < d := lt_of_lt_of_le (by positivity) low
  refine ⟨Nat.log 2 d,mem_Ico.mpr ⟨Nat.le_log_of_pow_le (by decide) low,
    Nat.log_lt_of_lt_pow pos.ne' ((Nat.sub_le ..).trans_lt hi)⟩,?_⟩
  have left := Nat.pow_log_le_self 2 pos.ne'
  have right := Nat.lt_pow_succ_log_self (by decide : 1 < 2) d
  rw [pow_succ,mul_comm] at right
  unfold d at *
  omega

theorem coarse {k : ℕ} (order : Ordered s a b) (pos : 0 < L) (fit : L ≤ s.card)
    (part : u ⊆ s) (diff : ∀ i ∈ u, b i/L = a i/L+k) :
    Pack s a b L u.card (4*(s.card+c)) := by
  have h := offset (k:=k) (g:=1) (m:=u.card) order pos part (by omega) le_rfl
    (fun i hi => by simpa only [Nat.div_one] using diff i hi) (fun _ => rfl)
  refine h.raise ?_
  rw [Nat.div_one]
  have := Nat.div_mul_le_self s.card L
  omega

theorem fine (order : Ordered s a b) (pos : 0 < L) (ht : 0 < t) (gt : t ≤ g)
    (fit : L*t ≤ s.card) (part : u ⊆ s)
    (band : ∀ i ∈ u, a i/L + g ≤ b i/L ∧ b i/L < a i/L + 2*g) :
    Pack s a b L u.card (2*(s.card/t)) := by
  let group (k : ℕ) := u.filter fun i => b i/L/g = a i/L/g + k
  have cover : u ⊆ group 1 ∪ group 2 := by
    intro i hi
    rcases gap_quotient (ht.trans_le gt) (band i hi).1 (band i hi).2 with e | e
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,e⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hi,e⟩)
  have total := (card_le_card cover).trans (card_union_le ..)
  have large : ∃ k : ℕ, 0 < k ∧ u.card ≤ 2*(group k).card := by
    by_cases h : u.card ≤ 2*(group 1).card
    · exact ⟨1,by decide,h⟩
    exact ⟨2,by decide,by omega⟩
  obtain ⟨k,nz,pay⟩ := large
  have sub : group k ⊆ u := filter_subset ..
  refine (offset (k:=k) (g:=g) order pos (sub.trans part) pay (card_le_card sub)
    (fun _ h => (mem_filter.mp h).2) (fun h => (nz.ne' h).elim)).raise ?_
  have top : s.card / L / g * L ≤ s.card/t := by
    apply (Nat.le_div_iff_mul_le ht).mpr
    rw [mul_right_comm]
    exact (Nat.mul_le_mul_right L ((Nat.mul_le_mul_left _ gt).trans
      (Nat.div_mul_le_self ..))).trans (Nat.div_mul_le_self ..)
  have := (Nat.le_div_iff_mul_le ht).mpr fit
  omega

end OnlineReachabilityPreservers.WindowPair
