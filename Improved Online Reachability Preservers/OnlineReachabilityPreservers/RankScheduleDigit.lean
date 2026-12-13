import OnlineReachabilityPreservers.RankSchedulePack

/-! Encode the offset of each score from the largest. At a band containing
no offset scale, the larger distances admit short codes. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.RankSchedule
open WindowPair Finset
variable {p q L N e h : ℕ} {s u : Finset (Fin p)} {a : Fin q → Fin p → ℕ} {b : Fin p → ℕ}
variable {T : ℕ}

/-- Each level pays for the preceding level's q coordinates and one
additional factor T. -/
def power (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => q * power q i + 1

theorem power_mono (q : ℕ) : Monotone (power q) := by
  apply monotone_nat_of_le_succ
  intro i
  induction i with
  | zero => simp [power]
  | succ i ih =>
    change q * power q i + 1 ≤ q * power q (i+1) + 1
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ ih) _

def span (q T i : ℕ) := T ^ power q i
def level (q T h i : ℕ) := h / span q T (i+1) * span q T (i+1)

/-- Among q+1 successive intervals of distances below h, some interval
misses all q entries. No ordering of those entries is needed. -/
theorem skip (pos : 0 < T) (d : Fin q → ℕ) (h : ℕ) :
    ∃ i : Fin (q+1), ∀ j, level q T h i.val ≤ d j → h - d j < span q T i.val := by
  by_contra! bad
  choose f hits far using bad
  have strict (i k : Fin (q+1)) (lt : i < k) : f i ≠ f k := by
    have lo := hits i
    have near : h - d (f i) < span q T (i.val+1) := by
      have p : 0 < span q T (i.val+1) := pow_pos pos _
      have := Nat.mod_add_div h (span q T (i.val+1))
      rw [mul_comm] at this
      have := Nat.mod_lt h p
      unfold level at lo
      omega
    have bound : span q T (i.val+1) ≤ span q T k.val :=
      Nat.pow_le_pow_right pos (power_mono _ lt)
    intro eq
    rw [eq] at near
    exact near.not_ge (bound.trans (far k))
  have inj : Function.Injective f := by
    intro i k e
    rcases lt_trichotomy i k with a|a|a
    · exact (strict i k a e).elim
    · exact a
    exact (strict k i a e.symm).elim
  have := Fintype.card_le_of_injective f inj
  simp at this

abbrev Digit (N : ℕ) := Fin (N+1) × Fin 3

/-- Zero encodes the base width. Positive codes count down from h. -/
def zoom (h e : ℕ) (d : Digit N) : ℕ :=
  if d.1.val = 0 then 1 else 2 ^ (h + 1 - d.1.val - e)

theorem digit {x y : ℕ} (lo : x ≤ y) (bound : Nat.log 2 (y/L-x/L) ≤ h)
    (hit : e ≤ Nat.log 2 (y/L-x/L) → h - Nat.log 2 (y/L-x/L) < N) :
    ∃ d : Digit N, y/(L*2^e)/zoom h e d = x/(L*2^e)/zoom h e d + d.2.val ∧
      (d.2.val = 0 → zoom h e d = 1) := by
  let a := x/L
  let b := y/L
  have ab : a ≤ b := Nat.div_le_div_right lo
  have cast (u r : ℕ) : u/(L*2^e)/2^r = u/L/2^(e+r) := by
    rw [pow_add,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul]
  by_cases near : b-a < 2^e
  · have small : b/2^e ≤ a/2^e + 1 := by
      have ht := Nat.lt_mul_div_succ a (by positivity : 0 < 2^e)
      have le := Nat.div_mul_le_self b (2^e)
      by_contra! large
      have step := Nat.mul_le_mul_right (2^e) (show a/2^e+2 ≤ b/2^e by omega)
      rw [add_mul,mul_comm (2:ℕ)] at step
      rw [mul_add,mul_one,mul_comm (2^e)] at ht
      omega
    let d : Digit N := (0,⟨b/2^e - a/2^e,by omega⟩)
    have eq : zoom h e d = 1 := by simp [zoom,d]
    refine ⟨d,?_,fun _ => eq⟩
    rw [eq,Nat.div_one,Nat.div_one,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul]
    change b/2^e = a/2^e + (b/2^e - a/2^e)
    exact (Nat.add_sub_of_le (Nat.div_le_div_right ab)).symm
  let j := Nat.log 2 (b-a)
  have pos : b-a ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by positivity : 0 < 2^e) (le_of_not_gt near))
  have ej : e ≤ j := Nat.le_log_of_pow_le (by decide) (le_of_not_gt near)
  have under : j ≤ h := bound
  have tiny : h-j < N := hit ej
  have s : a + 2^j ≤ b := by have : 2^j ≤ b-a := Nat.pow_log_le_self 2 pos; omega
  have l : b < a + 2*2^j := by
    have : b-a < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (b-a)
    rw [pow_succ,mul_comm] at this
    omega
  have found : ∃ k : Fin 3, k.val ≠ 0 ∧ b/2^j = a/2^j + k.val := by
    rcases gap_quotient (by positivity : 0 < 2^j) s l with one|two
    · exact ⟨1,by decide,one⟩
    exact ⟨2,by decide,two⟩
  obtain ⟨k,ne,same⟩ := found
  let d : Digit N := (⟨h+1-j,by omega⟩,k)
  have val : zoom h e d = 2^(j-e) := by
    change (if h+1-j = 0 then 1 else 2^(h+1-(h+1-j)-e)) = _
    rw [ite_eq_right (by omega),show h+1-(h+1-j) = j by omega]
  refine ⟨d,?_,fun z => (ne z).elim⟩
  rw [val,cast,cast,Nat.add_sub_of_le ej]
  exact same

end OnlineReachabilityPreservers.RankSchedule
