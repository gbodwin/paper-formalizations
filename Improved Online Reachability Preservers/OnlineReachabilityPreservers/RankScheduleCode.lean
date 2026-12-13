import OnlineReachabilityPreservers.RankScheduleDigit

/-! A width and q offsets fit in fewer than a constant times the number
of dyadic levels divided by T. All vertices share this set of codes. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.RankSchedule
open WindowPair Finset
variable {p q L N e h : ℕ} {s u : Finset (Fin p)} {a : Fin q → Fin p → ℕ} {b : Fin p → ℕ}
variable {T : ℕ}

abbrev Code (q T : ℕ) := Σ i : Fin (q+1),
  Fin (T^(power q (q+1) - power q (i.val+1))) × (Fin q → Digit (span q T i.val))

def scale (c : Code q T) := c.2.1.val * span q T (c.1.val+1)

def budget (q T : ℕ) := (q+1) * (6^q * T^(power q (q+1)-1))

theorem combine (T : ℕ) (i : Fin (q+1)) :
    T^(power q (q+1) - power q (i.val+1)) * span q T (i.val+1) = span q T (q+1) := by
  unfold span
  rw [← pow_add,Nat.sub_add_cancel (power_mono _ i.isLt)]

theorem count (pos : 0 < T) : Fintype.card (Code q T) ≤ budget q T := by
  rw [Fintype.card_sigma]
  have each (i : Fin (q+1)) :
      Fintype.card (Fin (T^(power q (q+1) - power q (i.val+1))) ×
        (Fin q → Digit (span q T i.val))) ≤ 6^q * T^(power q (q+1)-1) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    have head : 0 < span q T i.val := pow_pos pos _
    have fit := power_mono q i.isLt
    change q * power q i.val + 1 ≤ power q (q+1) at fit
    have e : power q (q+1) - power q (i.val+1) + power q i.val * q = power q (q+1)-1 := by
      rw [show power q (i.val+1) = q*power q i.val+1 from rfl, mul_comm (power q i.val)]
      omega
    have small : (span q T i.val + 1)*3 ≤ 6 * span q T i.val := by omega
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small q)).trans ?_
    rw [mul_pow,mul_left_comm,span,← pow_mul,← pow_add,e]
  exact (sum_le_sum (s:=univ) (fun i _ => each i)).trans_eq
    (by rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul];rfl)

def height (s : Finset (Fin p)) (L : ℕ) := Nat.log 2 (s.card/L)

def Fits (s : Finset (Fin p)) (a : Fin q → Fin p → ℕ) (b : Fin p → ℕ)
    (L : ℕ) (c : Code q T) (x : Fin p) :=
  let h := height s L
  let e := scale c
  e ≤ h ∧ ∀ j,
    let g := zoom h e (c.2.2 j)
    let k := (c.2.2 j).2.val
    b x/(L*2^e)/g = a j x/(L*2^e)/g + k ∧ (k = 0 → g = 1)

theorem encode (pos : 0 < T) (order : ∀ j, Ordered s (a j) b) (top : ∀ i, b i ≤ rank s i)
    (small : s.card/L < 2^span q T (q+1)) (x : Fin p) :
    ∃ c : Code q T, Fits s a b L c x := by
  let h := height s L
  have short : h < span q T (q+1) := Nat.log_lt_of_lt_pow' (pow_pos pos _).ne' small
  let d (j) := Nat.log 2 (b x/L - a j x/L)
  obtain ⟨i,miss⟩ := skip pos d h
  let e := level q T h i.val
  have bound (j) : d j ≤ h :=
    Nat.log_mono_right ((Nat.sub_le ..).trans (Nat.div_le_div_right ((top x).trans (rank_le ..))))
  choose f ok using fun j => digit (L:=L) (e:=e) (N:=span q T i.val)
    (order j x).1 (bound j) (miss j)
  have room := (Nat.div_lt_iff_lt_mul (show 0 < span q T (i.val+1) from pow_pos pos _)).mpr
    (short.trans_eq (combine T i).symm)
  exact ⟨⟨i,⟨_,room⟩,f⟩,Nat.div_mul_le_self ..,ok⟩

end OnlineReachabilityPreservers.RankSchedule
