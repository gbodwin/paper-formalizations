import RestorableShortestPaths.CoreWindowPhysical

/-!
# Choice of queues, phase counts and failure exponents

The sample thresholds can be capped at n+1 since no support is larger
than n. This also bounds the delay word by O(log n) bits even for a
very large confidence parameter. The delay space is a power of two.
-/

namespace RestorableShortestPaths.Distributed.Truncated

open Sample

variable {n σ L B f bits c r k d : Nat} {G : Graph (Fin n)}
  {w : Arc (Fin n) → Int} {ρ : Family (Fin n)}
  {net : Inputs n} {A : State n} {S : Finset (Fin n)}

def roundsLog (n c : Nat) := blocks n (c+8)
def window (n r k : Nat) := min (radius r k) (n+1)

theorem roundsLog_pos (n c : Nat) : 0 < roundsLog n c :=
  Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)

theorem window_bound (n : Nat) (hr : 0 < r) (hk : 0 < k) :
    0 < window n r k ∧ window n r k ≤ 2*r*k^2 ∧ window n r k ≤ n+1 := by
  obtain ⟨hp,hu⟩ := radius_range hr hk
  exact ⟨lt_min hp (Nat.succ_pos _),(min_le_left ..).trans hu,min_le_right ..⟩

theorem Suitable.hits {a : Sample.Mask n (denom r k)}
    (h : Suitable G ρ f r k a) : Hits G ρ f (window n r k) (roots a) := by
  intro t x hl
  have hm : (Counting.support G ρ f t x).card ≤ n := by
    simpa using (Counting.support G ρ f t x).card_le_univ
  apply h.2 t x
  unfold window radius at hl
  omega

def capacity₁ (σ L B : Nat) := σ*(2*width L B)
def capacity₂ (σ L B : Nat) := σ*(8*(width L B+1)*width L B)
def delayBits (σ L : Nat) := (capacity₁ σ L (2*L)).log2+1
def delaySize (σ L : Nat) := 2^(delayBits σ L)

theorem delay_range (hs : 0 < σ) (L : Nat) :
    0 < delaySize σ L ∧ capacity₁ σ L (2*L) ≤ delaySize σ L ∧
      delaySize σ L ≤ 2 * capacity₁ σ L (2*L) := by
  have hc : 0 < capacity₁ σ L (2*L) :=
    Nat.mul_pos hs (Nat.mul_pos (by decide) (Nat.succ_pos _))
  refine ⟨Nat.pow_pos (by decide),Nat.le_of_lt Nat.lt_log2_self,?_⟩
  rw [delaySize,delayBits,Nat.pow_succ,Nat.mul_comm _ 2]
  exact Nat.mul_le_mul_left _ (Nat.log2_self_le hc.ne')

theorem delay_small (hn : 2 ≤ n) (hs : 0 < σ) (hσ : σ ≤ n) (hl : L ≤ n+1) :
    delaySize σ L ≤ 20*n*n := by
  apply (delay_range hs L).2.2.trans
  have hh : width L (2*L) ≤ 5*n := by unfold width;omega
  exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hσ (Nat.mul_le_mul_left 2 hh))).trans
    (le_of_eq (by ring))

theorem delay_scale (hn : 2 ≤ n) (hs : 0 < σ) (hσ : σ ≤ n) (hl : L ≤ n+1)
    (c : Nat) :
    n*(L+2*L+delaySize σ L)*n^(c+3) ≤ 2^roundsLog n c := by
  have hq := delay_small hn hs hσ hl
  have hp : L+2*L+delaySize σ L ≤ 32*n*n := by nlinarith
  have hb : 32 ≤ n^5 := by simpa using Nat.pow_le_pow_left hn 5
  calc
    _ ≤ n*(n^5*n*n)*n^(c+3) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (hp.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb))))
    _ = n^(c+11) := by rw [Nat.pow_add,Nat.pow_add];ring
    _ ≤ n^(c+8+4) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ _ := by
      rw [roundsLog,blocks,Nat.mul_comm (c+8+4),Nat.pow_mul]
      exact Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_log2_self) _

theorem single_often (h : ExactRows G ρ w S A) (hg : Generated G w (ρ []))
    (hn : 2 ≤ n) (hs : 0 < σ) (hσ : σ ≤ n) (hS : S.card ≤ σ)
    (hl : L ≤ n+1) (c : Nat) :
    Usually n (c+3) (fun a : Shift (addresses₁ n) (delaySize σ L) =>
      NoOverflow (singles A net bits L (2*L)) (L+2*L) (3*roundsLog n c) a) := by
  apply shift_often (delay_range hs L).1 (roundsLog_pos _ _) _ (delay_scale hn hs hσ hl c)
  intro x
  exact (h.single_count hg x).trans ((Nat.mul_le_mul_right _ hS).trans (delay_range hs L).2.1)

theorem serial_one (h : ExactRows G ρ w S A) (hg : Generated G w (ρ []))
    (hS : S.card ≤ σ) :
    NoOverflow (singles A net bits L B) (L+B) (capacity₁ σ L B) (plain _) :=
  deterministic _ _ fun x => (h.single_count hg x).trans (Nat.mul_le_mul_right _ hS)

theorem serial_two (h : ExactRows G ρ w S A) (hg : Generates G f w ρ)
    (hn : Incoming G w net) (hf : 2 ≤ f) (hw : FamilyFits G ρ w f bits)
    (hS : S.card ≤ σ) :
    NoOverflow (doubles A net bits L B) (L+B) (capacity₂ σ L B) (plain _) :=
  deterministic _ _ fun x => (h.double_count hg hn hf hw x).trans (Nat.mul_le_mul_right _ hS)

end RestorableShortestPaths.Distributed.Truncated
