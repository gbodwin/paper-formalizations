import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Uniform samples without replacement. All probability bounds are
inequalities of counts. No approximation of a real logarithm is used. -/

namespace ShortcutComm.Sampling
variable {r g n k D h : ℕ}

/-- The ratio of binomial coefficients is at most the miss probability
of k independent draws with replacement. -/
theorem choose_ratio (hr : r ≤ n) (k : ℕ) :
    r.choose k * n^k ≤ n.choose k * r^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : r < k+1
    · rw [Nat.choose_eq_zero_of_lt hk,Nat.zero_mul]; exact Nat.zero_le _
    have cross : (r-k)*n ≤ (n-k)*r := by
      rw [Nat.sub_mul,Nat.sub_mul, Nat.mul_comm r n]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_left k hr) _
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
    calc
      _ = r.choose k * n^k * ((r-k)*n) := by
        rw [Nat.mul_right_comm, Nat.choose_succ_right_eq, Nat.pow_succ]; ring
      _ ≤ n.choose k * r^k * ((n-k)*r) := Nat.mul_le_mul ih cross
      _ = _ := by rw [Nat.mul_right_comm (n.choose (k+1)), Nat.choose_succ_right_eq, Nat.pow_succ]; ring

/-- Elementary binomial lower bound used to get a factor of two. -/
theorem first_two_terms (r g k : ℕ) :
    (r + k*g) * r^k ≤ r * (r+g)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ ≤ (r + k*g) * r^k * (r+g) := by
        rw [Nat.pow_succ]
        have hx : (r + k.succ*g) * r ≤ (r+k*g) * (r+g) := by
          rw [Nat.succ_mul]; nlinarith [Nat.zero_le (k*g*g)]
        exact (show (r + k.succ*g) * (r^k * r) = (r + k.succ*g) * r * r^k by ring).le.trans
          ((Nat.mul_le_mul_right (r^k) hx).trans (le_of_eq (by ring)))
      _ ≤ r * (r+g)^k * (r+g) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [Nat.pow_succ,Nat.mul_assoc]

theorem block (r g k : ℕ) (h : r ≤ k*g) (hk : 0 < k) : 2 * r^k ≤ (r+g)^k := by
  by_cases hr : r = 0
  · rw [hr, Nat.zero_pow hk, Nat.mul_zero]; exact Nat.zero_le _
  · apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hr)
    refine le_trans ?_ (first_two_terms r g k)
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)

theorem blocks (r g k b h : ℕ) (hbg : r ≤ b*g) (hb : 0 < b) (hbk : h*b ≤ k) :
    2^h * r^k ≤ (r+g)^k := by
  have ha := Nat.pow_le_pow_left (block r g b hbg hb) h
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul] at ha
  have hex : k = b*h + (k-b*h) := by rw [Nat.mul_comm b h]; omega
  calc
    _ = 2^h * r^(b*h) * r^(k-b*h) := by rw [Nat.mul_assoc,← Nat.pow_add,← hex]
    _ ≤ (r+g)^(b*h) * (r+g)^(k-b*h) :=
      Nat.mul_le_mul ha (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)
    _ = _ := by rw [← Nat.pow_add,← hex]

def ceilDiv (m d : ℕ) := (m + d - 1) / d

theorem ceil_upper (m : ℕ) (hd : 0 < D) : m ≤ ceilDiv m D * D := by
  have h := Nat.lt_mul_div_succ (m+D-1) hd
  rw [Nat.mul_succ, Nat.mul_comm D] at h
  unfold ceilDiv
  omega

theorem ceil_lower (m : ℕ) (hd : 0 < D) : ceilDiv m D * D < m + D := by
  unfold ceilDiv
  have := Nat.div_mul_le_self (m+D-1) D
  omega

/-- Exact integer cutoff min(n, ⌈32 h n / D⌉). -/
def size (n D h : ℕ) := min n (ceilDiv (32*h*n) D)

theorem size_le (n D h : ℕ) : size n D h ≤ n := Nat.min_le_left _ _

theorem size_mul (n h : ℕ) (hd : 0 < D) : size n D h * D ≤ 32*h*n + D :=
  le_trans (Nat.mul_le_mul_right _ (Nat.min_le_right _ _)) (le_of_lt (ceil_lower _ hd))

theorem avoid (hd : 0 < D) (hg : D ≤ 16*g) (hn : g ≤ n) (h : ℕ) :
    2^h * (n-g).choose (size n D h) ≤ n.choose (size n D h) := by
  by_cases hs : size n D h = n
  · rw [hs, Nat.choose_eq_zero_of_lt (show n-g < n by omega), Nat.mul_zero]
    exact Nat.zero_le _
  have hcut : size n D h = ceilDiv (32*h*n) D := by unfold size at *; omega
  let b := ceilDiv (16*n) D
  have hlow : 16*n ≤ b*D := ceil_upper _ hd
  have hhigh : b*D < 16*n+D := ceil_lower _ hd
  have hb : 0 < b := by
    by_contra hh
    have he : b = 0 := by omega
    rw [he, Nat.zero_mul] at hlow
    omega
  have hbg : n-g ≤ b*g := by
    have hu := Nat.mul_le_mul_left b hg
    rw [Nat.mul_left_comm] at hu
    omega
  have hbk : h*b ≤ size n D h := by
    apply Nat.le_of_mul_le_mul_right _ hd
    rw [hcut,Nat.mul_assoc]
    refine le_trans ?_ (ceil_upper _ hd)
    have hbound : b*D ≤ 32*n := by omega
    exact (Nat.mul_le_mul_left h hbound).trans (le_of_eq (by ring))
  have hh := blocks (n-g) g _ b h hbg hb hbk
  rw [Nat.sub_add_cancel hn] at hh
  have hn' : 0 < n := by omega
  let k := size n D h
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hn' (n := k))
  calc
    _ = 2^h * ((n-g).choose k * n^k) := Nat.mul_assoc _ _ _
    _ ≤ 2^h * (n.choose k * (n-g)^k) :=
      Nat.mul_le_mul_left _ (choose_ratio (Nat.sub_le n g) k)
    _ = n.choose k * (2^h * (n-g)^k) := Nat.mul_left_comm _ _ _
    _ ≤ n.choose k * n^k := Nat.mul_le_mul_left _ hh

variable {α : Type}

def samples (s : Finset α) (D h : ℕ) := s.powersetCard (size s.card D h)

theorem sample_mem {s t : Finset α} :
    t ∈ samples s D h ↔ t ⊆ s ∧ t.card = size s.card D h := Finset.mem_powersetCard

theorem samples_nonempty (s : Finset α) (D h : ℕ) : (samples s D h).Nonempty := by
  rw [← Finset.card_pos, samples,Finset.card_powersetCard]
  exact Nat.choose_pos (size_le _ _ _)

/-- The fraction of samples missing any given large subset is at most 2⁻ʰ. -/
theorem miss [DecidableEq α] (s u : Finset α) (hd : 0 < D) (hu : u ⊆ s) (hg : D ≤ 16*u.card) (h : ℕ) :
    2^h * ((samples s D h).filter fun t => Disjoint t u).card ≤ (samples s D h).card := by
  have he : ((samples s D h).filter fun t => Disjoint t u) =
      (s \ u).powersetCard (size s.card D h) := by
    ext t
    rw [Finset.mem_filter, sample_mem, Finset.mem_powersetCard, Finset.disjoint_left]
    constructor
    · rintro ⟨⟨hs,hc⟩,he⟩
      exact ⟨fun _ hx => Finset.mem_sdiff.mpr ⟨hs hx,he hx⟩,hc⟩
    · rintro ⟨hs,hc⟩
      exact ⟨⟨fun _ hx => (Finset.mem_sdiff.mp (hs hx)).1,hc⟩,
        fun _ hx => (Finset.mem_sdiff.mp (hs hx)).2⟩
  rw [he,samples,Finset.card_powersetCard,Finset.card_powersetCard,
    Finset.card_sdiff_of_subset hu]
  exact avoid hd hg (Finset.card_le_card hu) h

end ShortcutComm.Sampling
