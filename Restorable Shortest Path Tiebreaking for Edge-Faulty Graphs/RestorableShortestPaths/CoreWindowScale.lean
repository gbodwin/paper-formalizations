import RestorableShortestPaths.CoreWindowPreservers

/-!
# Root parameters for the two distributed constructions

For exponent A = 2 or 8 choose r as the least integer with n ≤ σ r^A.
Use r for the final sampling scale and r² for the earlier two-fault
stage. This makes both stages oblivious to the actual random sample
sizes. The endpoint count is charged against σ r^(A−1).
-/

namespace RestorableShortestPaths.Distributed.Truncated

variable {n σ a r C M K : Nat}

private theorem exists_scale (h : 0 < σ ∧ σ ≤ n ∧ 0 < a) : ∃ r, n ≤ σ*r^a :=
  ⟨n,(Nat.le_self_pow h.2.2.ne' _).trans (Nat.le_mul_of_pos_left _ h.1)⟩

def root (n σ a : Nat) : Nat :=
  if h : 0 < σ ∧ σ ≤ n ∧ 0 < a then Nat.find (exists_scale h) else 1

structure Scale (n σ a r : Nat) : Prop where
  source : 0 < σ
  subset : σ ≤ n
  exponent : 0 < a
  pos : 0 < r
  lower : n ≤ σ*r^a
  upper : σ*r^a ≤ 2^a*n

theorem root_spec (hs : 0 < σ) (hn : σ ≤ n) (ha : 0 < a) :
    Scale n σ a (root n σ a) := by
  have h := And.intro hs (And.intro hn ha)
  rw [root,dite_eq_left h]
  let r := Nat.find (exists_scale h)
  have hl : n ≤ σ*r^a := Nat.find_spec (exists_scale h)
  have hr : 0 < r := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh,Nat.zero_pow ha,Nat.mul_zero] at hl
    omega
  refine ⟨hs,hn,ha,hr,hl,?_⟩
  change σ*r^a ≤ _
  by_cases he : r = 1
  · rw [he,Nat.one_pow,Nat.mul_one]
    exact hn.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
  have hu : σ*(r-1)^a < n := Nat.lt_of_not_ge (Nat.find_min (exists_scale h)
    (show r-1 < r by omega))
  calc
    _ ≤ σ*(2*(r-1))^a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = 2^a*(σ*(r-1)^a) := by rw [Nat.mul_pow];ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ hu.le

def units (σ a r : Nat) := σ*r^(a-1)

theorem Scale.units_pos (h : Scale n σ a r) : 0 < units σ a r :=
  Nat.mul_pos h.source (Nat.pow_pos h.pos)

theorem Scale.units_le (h : Scale n σ a r) : units σ a r ≤ 2^a*n := by
  apply Nat.le_trans _ h.upper
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h.pos (Nat.sub_le ..))

theorem Scale.units_bound (h : Scale n σ a r) :
    (units σ a r)^a ≤ (2^a)^(a-1) * n^(a-1) * σ := by
  have ha := h.exponent
  calc
    _ = (σ*r^a)^(a-1)*σ := by
      rw [units,Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm (a-1) a]
      have he : σ^a = σ^(a-1)*σ := by rw [← Nat.pow_succ,show (a-1).succ = a by omega]
      rw [he]
      ac_rfl
    _ ≤ (2^a*n)^(a-1)*σ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h.upper _)
    _ = _ := by rw [Nat.mul_pow]

theorem Scale.powered (h : Scale n σ a r) (hm : M ≤ K * units σ a r) :
    M^a ≤ (K * 2^a)^a * n^(a-1) * σ := by
  calc
    _ ≤ (K*units σ a r)^a := Nat.pow_le_pow_left hm _
    _ = K^a * (units σ a r)^a := by rw [Nat.mul_pow]
    _ ≤ K^a * ((2^a)^(a-1) * n^(a-1) * σ) := Nat.mul_le_mul_left _ h.units_bound
    _ ≤ K^a * ((2^a)^a * n^(a-1) * σ) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
        (Nat.pow_pos (by decide)) (Nat.sub_le ..))))
    _ = _ := by rw [Nat.mul_pow K];ac_rfl

theorem Scale.edges (h : Scale n σ a r) (hm : M ≤ K * units σ a r * n) :
    M^a ≤ (K * 2^a)^a * n^(2*a-1) * σ := by
  have ha := h.exponent
  calc
    _ ≤ (K*units σ a r*n)^a := Nat.pow_le_pow_left hm _
    _ = (K*units σ a r)^a*n^a := by rw [Nat.mul_pow]
    _ ≤ ((K*2^a)^a*n^(a-1)*σ)*n^a :=
      Nat.mul_le_mul_right _ (h.powered (Nat.le_refl _))
    _ = _ := by
      rw [show 2*a-1 = a-1+a by omega,Nat.pow_add]
      ring

theorem sampled_size {S R : Finset (Fin n)}
    (hr : 0 < r) (hs : S.card*r ≤ K) (hc : R.card*r ≤ 2*n) (hn : n ≤ K) :
    (S ∪ R).card ≤ 3*K/r := by
  apply (Nat.le_div_iff_mul_le hr).mpr
  apply (Nat.mul_le_mul_right _ (Finset.card_union_le _ _)).trans
  rw [Nat.add_mul]
  omega

end RestorableShortestPaths.Distributed.Truncated
