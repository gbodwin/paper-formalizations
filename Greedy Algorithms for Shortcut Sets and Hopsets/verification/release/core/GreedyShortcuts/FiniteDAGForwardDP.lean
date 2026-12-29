import GreedyShortcuts.FiniteDistanceDP

/-! One forward sweep computes all distances from a source in a
topologically indexed DAG. The sentinel clips, but does not disguise,
an unreachable destination. -/

namespace GreedyShortcuts.FiniteDAGForwardDP

open SimpleGraph DirectedPaths FiniteDistanceDP
open LinearDistancePreservers.ConsistentTiebreaking

variable {n : ℕ}

def relax (edge : Fin n → Fin n → Bool) (weight : Fin n → Fin n → ℕ)
    (row : Vector ℕ n) (u : Fin n) : Vector ℕ n :=
  let sourcePrice := row[u]
  Vector.ofFn fun v =>
    if u < v ∧ edge u v = true then min row[v] (sourcePrice + weight u v) else row[v]

def rows (edge : Fin n → Fin n → Bool) (weight : Fin n → Fin n → ℕ)
    (cap : ℕ) (s : Fin n) : ℕ → Vector ℕ n
  | 0 => Vector.ofFn fun v => if v = s then 0 else cap
  | k+1 =>
    let previous := rows edge weight cap s k
    if hk : k < n then relax edge weight previous ⟨k, hk⟩ else previous

def price (edge : Fin n → Fin n → Bool) (weight : Fin n → Fin n → ℕ)
    (cap : ℕ) (s : Fin n) (k : ℕ) (v : Fin n) : ℕ := (rows edge weight cap s k)[v]

private theorem relax_get (edge : Fin n → Fin n → Bool) (weight : Fin n → Fin n → ℕ)
    (row : Vector ℕ n) (u v : Fin n) :
    (relax edge weight row u)[v] =
      if u < v ∧ edge u v = true then min row[v] (row[u] + weight u v) else row[v] := by
  simp [relax]

theorem price_succ_le (edge : Fin n → Fin n → Bool) (weight : Fin n → Fin n → ℕ)
    (cap : ℕ) (s : Fin n) (k : ℕ) (v : Fin n) :
    price edge weight cap s (k+1) v ≤ price edge weight cap s k v := by
  unfold price
  rw [rows]
  split
  · rw [relax_get]
    split
    · exact min_le_left _ _
    · exact le_rfl
  · exact le_rfl

theorem price_antitone (edge : Fin n → Fin n → Bool) (weight : Fin n → Fin n → ℕ)
    (cap : ℕ) (s v : Fin n) : Antitone (fun k => price edge weight cap s k v) :=
  antitone_nat_of_succ_le (fun k => price_succ_le edge weight cap s k v)

theorem price_le_cap (edge : Fin n → Fin n → Bool) (weight : Fin n → Fin n → ℕ)
    (cap : ℕ) (s : Fin n) (k : ℕ) (v : Fin n) : price edge weight cap s k v ≤ cap := by
  apply (price_antitone edge weight cap s v (Nat.zero_le k)).trans
  by_cases h : v = s <;> simp [price, rows, h]

private theorem edge_relaxed (edge : Fin n → Fin n → Bool) (weight : Fin n → Fin n → ℕ)
    (cap : ℕ) (s : Fin n) {u v : Fin n} (huv : u < v) (he : edge u v = true) :
    price edge weight cap s (u.val+1) v ≤ price edge weight cap s u.val u + weight u v := by
  unfold price
  rw [rows, dite_eq_left u.isLt, relax_get]
  exact (ite_eq_left (And.intro huv he)).le.trans (min_le_right _ _)

/-- An old price at a path's start can be propagated through the whole
path in this same sweep. Every tail is processed before every later tail. -/
theorem price_le_through_walk (edge : Fin n → Fin n → Bool) (weight : Fin n → Fin n → ℕ)
    (cap : ℕ) (s : Fin n) (horder : ∀ u v, u ≠ v → edge u v = true → u < v)
    {u t : Fin n} (p : DWalk u t) (hp : Allowed (fun u v => edge u v = true) p)
    (k : ℕ) (hk : k ≤ u.val) :
    price edge weight cap s n t ≤ price edge weight cap s k u + walkCost weight p := by
  induction p generalizing k with
  | @nil a => simpa using price_antitone edge weight cap s a (hk.trans a.isLt.le)
  | @cons a b t hab p ih =>
    obtain ⟨he, hp⟩ := (allowed_cons (fun u v => edge u v = true) hab p).mp hp
    have hlt := horder a b hab.ne he
    have hTail := ih hp (a.val+1) hlt
    have hHead := edge_relaxed edge weight cap s hlt he
    have hOld := price_antitone edge weight cap s a hk
    change price edge weight cap s a.val a ≤ price edge weight cap s k a at hOld
    rw [walkCost_cons]
    omega

theorem price_le_walk (edge : Fin n → Fin n → Bool) (weight : Fin n → Fin n → ℕ)
    (cap : ℕ) (horder : ∀ u v, u ≠ v → edge u v = true → u < v)
    {s t : Fin n} (p : DWalk s t) (hp : Allowed (fun u v => edge u v = true) p) :
    price edge weight cap s n t ≤ walkCost weight p := by
  simpa [price, rows] using price_le_through_walk edge weight cap s horder p hp 0 (Nat.zero_le _)

private theorem cost_append (weight : Fin n → Fin n → ℕ) {s u v : Fin n}
    (p : DWalk s u) (q : DWalk u v) :
    walkCost weight (p.append q) = walkCost weight p + walkCost weight q := by
  induction p with
  | nil => simp
  | cons h p ih => simp [Walk.cons_append, ih, Nat.add_assoc]

/-- Every finite price produced by the sweep has a literal permitted
walk witness, even when the input labels were not topologically ordered. -/
theorem price_sound (edge : Fin n → Fin n → Bool) (weight : Fin n → Fin n → ℕ)
    (cap : ℕ) (s : Fin n) (k : ℕ) (v : Fin n) (hv : price edge weight cap s k v < cap) :
    ∃ p : DWalk s v, Allowed (fun u v => edge u v = true) p ∧
      walkCost weight p = price edge weight cap s k v := by
  induction k generalizing v with
  | zero =>
    by_cases h : v = s
    · subst v
      exact ⟨.nil, allowed_nil _ _, by simp [price, rows]⟩
    · simp [price, rows, h] at hv
  | succ k ih =>
    by_cases hk : k < n
    · let u : Fin n := ⟨k, hk⟩
      have hstep : price edge weight cap s (k+1) v =
          if u < v ∧ edge u v = true then
            min (price edge weight cap s k v) (price edge weight cap s k u + weight u v)
          else price edge weight cap s k v := by
        unfold price
        rw [rows, dite_eq_left hk, relax_get]
      by_cases he : u < v ∧ edge u v = true
      · rw [hstep, ite_eq_left he] at hv ⊢
        by_cases hle : price edge weight cap s k v ≤ price edge weight cap s k u + weight u v
        · rw [min_eq_left hle] at hv ⊢
          exact ih v hv
        · rw [min_eq_right (Nat.le_of_not_ge hle)] at hv ⊢
          obtain ⟨p, hp, hCost⟩ := ih u (by omega)
          have hne : u ≠ v := ne_of_lt he.1
          let q : DWalk u v := .cons (by simpa using hne) .nil
          exact ⟨p.append q, (allowed_append _ p q).mpr ⟨hp, by simp [q, he.2]⟩,
            by simp [cost_append, q, hCost]⟩
      · rw [hstep, ite_eq_right he] at hv ⊢
        exact ih v hv
    · have hstep : price edge weight cap s (k+1) v = price edge weight cap s k v := by
        simp [price, rows, hk]
      rw [hstep] at hv ⊢
      exact ih v hv

theorem walk_length_le_index_gap (edge : Fin n → Fin n → Bool)
    (horder : ∀ u v, u ≠ v → edge u v = true → u < v)
    {s t : Fin n} (p : DWalk s t) (hp : Allowed (fun a b => edge a b = true) p) :
    s.val + p.length ≤ t.val := by
  induction p with
  | nil => simp
  | @cons a b t hab p ih =>
    obtain ⟨he, hp⟩ := (allowed_cons (fun a b => edge a b = true) hab p).mp hp
    have hlt : a.val < b.val := horder a b hab.ne he
    have hTail := ih hp
    simp only [Walk.length_cons]
    omega

/-- The single forward sweep gives the same clipped value as the
existing finite-horizon minimum, for every target at once. -/
theorem price_eq_horizon (edge : Fin n → Fin n → Bool) (weight : Fin n → Fin n → ℕ)
    (cap : ℕ) (horder : ∀ u v, u ≠ v → edge u v = true → u < v) (s t : Fin n) :
    price edge weight cap s n t = value edge weight cap t n s := by
  apply Nat.le_antisymm
  · by_cases h : value edge weight cap t n s < cap
    · obtain ⟨p, hp, _, hc⟩ := value_sound edge weight cap t n s h
      exact (price_le_walk edge weight cap horder p hp).trans_eq hc
    · exact (price_le_cap edge weight cap s n t).trans (by omega)
  · by_cases h : price edge weight cap s n t < cap
    · obtain ⟨p, hp, hc⟩ := price_sound edge weight cap s n t h
      have hlen : p.length ≤ n := by
        have hgap := walk_length_le_index_gap edge horder p hp
        have ht := t.isLt
        omega
      exact (value_le_walk edge weight cap t n p hp hlen).trans_eq hc
    · exact (value_le_cap edge weight cap t s n).trans (by omega)

/-- Structural count of the outgoing slots in the actual indexed loop.
Initial vector construction and the supplied edge/weight operations are
accounted for separately. -/
def relaxSlots (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => relaxSlots n k + if k < n then n else 0

theorem relaxSlots_eq (n k : ℕ) (hk : k ≤ n) : relaxSlots n k = k*n := by
  induction k with
  | zero => simp [relaxSlots]
  | succ k ih =>
    rw [relaxSlots, ite_eq_left (by omega : k < n), ih (by omega), Nat.succ_mul]

end GreedyShortcuts.FiniteDAGForwardDP
