import RestorableShortestPaths.CoreSpannerRuns

/-!
# Round bounds for the distributed additive spanners

The startup phase learns the common parameters, then each vertex sends
its center bit and its low-coverage bit. The publicly computed quota
lets the spanner use the preserver without a separate source census.
-/

namespace RestorableShortestPaths.Distributed.Additive

open Local Discovery Truncated

variable {n i D c b K M t : Nat} {G : Graph (Fin n)} {P : Neighbors n} {o : Fin n}

def startup (i : Nat) := expense i + 2*2^i + 2
def elapsed₁ (n c i : Nat) := startup i + 1 + (2*2^i + quota n 1 c) + 1
def elapsed₂ (n c i : Nat) := startup i + total₂ n (quota n 2 c) (2*2^i) (c+2)
def elapsed₃ (n c i : Nat) := startup i + total₃ n (quota n 8 c) (2*2^i) (c+2)
def speed₂ (n c : Nat) := factor 2 c (160 * (roundsLog n (c+2))^3)
def speed₃ (n c : Nat) := factor 8 c (25000 * (roundsLog n (c+2))^6)

def Runtime (n b D K rounds : Nat) : Prop :=
  ∃ z, rounds ≤ 72*D+z ∧ z^(b+1) ≤ (K*2^(b+1))^(b+1) * n^b

theorem runtime_of_cost (hn : 2 ≤ n) (h : M ≤ 72*D + K * (scale n b)^b) :
    Runtime n b D K M := by
  refine ⟨_,h,?_⟩
  have hh := (scaled hn b).powered (K := K) (Nat.le_refl (K*units 1 (b+1) (scale n b)))
  simpa only [units,Nat.one_mul,Nat.mul_one,Nat.add_sub_cancel] using hh

theorem startup_cost (h : Bounds G P o D i) (hd : 0 < D) :
    startup i + 3*(2*2^i) + 2 ≤ 72*D := by
  have h₁ := h.rounds
  have h₂ := h.size
  unfold startup
  omega

theorem runtime₁ (hn : 2 ≤ n) (h : Bounds G P o D i) (hd : 0 < D) (c : Nat) :
    Runtime n 1 D (coeff 1 c) (elapsed₁ n c i) := by
  have ht := startup_cost h hd
  have hh := quota_sharp hn (show 0 < 1 by decide) c
  apply runtime_of_cost hn
  unfold elapsed₁
  omega

theorem runtime_of_time (hn : 2 ≤ n) (h : Bounds G P o D i) (hd : 0 < D)
    (hb : 0 < b) (ht : Time n (quota n b c) (2*2^i) (c+2) b t K M) :
    Runtime n b D (factor b c (K * (roundsLog n (c+2))^t)) (startup i + M) := by
  obtain ⟨z,hz,hh⟩ := ht
  have h₁ := duration hn hb hh
  have h₂ := startup_cost h hd
  apply runtime_of_cost hn
  omega

theorem runtime₂ (hn : 2 ≤ n) (h : Bounds G P o D i) (hd : 0 < D) (c : Nat) :
    Runtime n 2 D (speed₂ n c) (elapsed₂ n c i) := by
  obtain ⟨hl,hu,_⟩ := quota_bound hn 2 c
  exact runtime_of_time hn h hd (by decide) (time₂ hl hu _ _)

theorem runtime₃ (hn : 2 ≤ n) (h : Bounds G P o D i) (hd : 0 < D) (c : Nat) :
    Runtime n 8 D (speed₃ n c) (elapsed₃ n c i) := by
  obtain ⟨hl,hu,_⟩ := quota_bound hn 8 c
  exact runtime_of_time hn h hd (by decide) (time₃ hl hu _ _)

/-- The explicit 5/6 exponent printed in the second clause follows from
the stronger 2/3 exponent of runtime₂. -/
theorem printed₂ (hn : 2 ≤ n) (h : Runtime n 2 D K M) :
    ∃ z, M ≤ 72*D + z ∧ z^6 ≤ (K*2^3)^6 * n^5 := by
  obtain ⟨z,hz,hl⟩ := h
  refine ⟨_,hz,?_⟩
  have hh := Nat.pow_le_pow_left hl 2
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul] at hh
  exact hh.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide)))

end RestorableShortestPaths.Distributed.Additive
