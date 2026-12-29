import Detour.Ranks

namespace VeryFaulty.Detour
variable {d r : ℕ}

/-- Grid walks avoiding one nominated arc. Their directions may change freely. -/
inductive Trace (e : Point × Point) (p : Point) : Point → ℕ → Prop
  | nil : Trace e p p 0
  | snoc {q : Point} {m : ℕ} (b : ℕ) : Trace e p q m →
      (q,go q b 1) ≠ e → Trace e p (go q b 1) (m+1)

def lhs (a : ℕ) (p q : Point) := p.2 + 2*a*q.1
def rhs (a : ℕ) (p q : Point) (m : ℕ) := q.2 + m*a^2 + 2*a*p.1

theorem trace_score {e : Point × Point} {p q : Point} {m : ℕ}
    (a : ℕ) (path : Trace e p q m) :
    lhs a p q ≤ rhs a p q m ∧
    (lhs a p q = rhs a p q m → q = go p a m ∧
      ∀ i < m, (go p a i,go p a (i+1)) ≠ e) := by
  induction path with
  | nil => exact ⟨by simp [lhs,rhs],fun _ => ⟨by simp [go],by simp⟩⟩
  | @snoc q m b _ safe ih =>
    have aux : lhs a p (go q b 1) = lhs a p q + 2*a*b := by simp [lhs,go]; ring
    have aux' : rhs a p (go q b 1) (m+1) = rhs a p q m + (a^2+b^2) := by
      simp [rhs,go]; ring
    rw [aux,aux']
    have le : 2*a*b ≤ a^2+b^2 := by nlinarith [sq_nonneg ((a : ℤ) - b)]
    refine ⟨Nat.add_le_add ih.1 le,?_⟩
    intro h
    obtain rfl : b = a := by
      have : 2*a*b = a^2+b^2 := by omega
      rcases lt_trichotomy b a with l|l|l
      · nlinarith
      · exact l
      · nlinarith
    obtain ⟨eq,avoid⟩ := ih.2 (by omega)
    have next : go q b 1 = go p b (m+1) := by
      rw [eq]; simp [go,Nat.succ_mul,add_assoc]
    refine ⟨next,?_⟩
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with l|rfl
    · exact avoid i l
    rw [← next,← eq]; exact safe

theorem price {e : Point × Point} {a b : Job d r} {m : ℕ}
    (same : a.1 = b.1) (path : Trace e (start a) (loc b (K r)) m) :
    K r + w a ≤ m + w b ∧
    (K r + w a = m + w b → w a = w b ∧ ∀ i < K r, step a i ≠ e) := by
  obtain ⟨c,hc⟩ := trace_score (slope a.1) path
  have k0 := xpos a.1
  have pos : 0 < slope a.1 := by omega
  have h :
      lhs (slope a.1) (start a) (loc b (K r)) + (m+w b)*slope a.1^2 =
      rhs (slope a.1) (start a) (loc b (K r)) m + (K r+w a)*slope a.1^2 := by
    unfold lhs rhs loc go start; simp only [←same]; ring
  constructor
  · apply (Nat.mul_le_mul_right_iff (Nat.pow_pos pos (n := 2))).mp
    omega
  intro eq
  rw [eq] at h
  obtain ⟨ep,ess⟩ := hc (by omega)
  have u := congrArg Prod.fst ep
  simp only [loc,go,start,←same, Nat.add_left_cancel_iff] at u
  obtain rfl := (Nat.mul_left_inj pos.ne').mp u
  exact ⟨by omega,ess⟩

end VeryFaulty.Detour
