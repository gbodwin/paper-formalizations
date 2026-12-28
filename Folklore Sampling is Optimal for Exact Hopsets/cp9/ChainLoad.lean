import Chains
namespace BH.Chains
open Finset

/-- The two factors which Appendix A needs. For multiple paths count the
old common segment in vertices. This pays for both boundary chains. -/
theorem chain_charge {k m L d z i j : ℕ}
    (offset : i+z = k*d+j) (hj : j < k) (far : d < L)
    (same : d=0 → m ≤ L)
    (many : 1 < m → 0 < d → m*(d+1) ≤ L) :
    m*z ≤ k*L := by
  have step : z ≤ k*(d+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
  by_cases small : m ≤ 1
  · have a : m*z ≤ z := (Nat.mul_le_mul_right z small).trans (by simp)
    exact a.trans (step.trans (Nat.mul_le_mul_left k far))
  have h : m*(d+1) ≤ L := by
    by_cases hd : d = 0
    · simpa [hd] using same hd
    · exact many (by omega) (by omega)
  exact (Nat.mul_le_mul_left m step).trans (by
    rw [←Nat.mul_assoc,Nat.mul_comm m k,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ h)

variable {J V : Type}

/-- The profile concerns the number of labels at prescribed positions.
For layered families these positions are determined by the shared vertices. -/
def Profile (I : Finset J) (P : J → ℕ → V) (L b : ℕ) :=
  (∀ x s, s < L → ∀ T ⊆ I, (∀ j ∈ T, P j s = x) → T.card ≤ b) ∧
  ∀ x y s d, 0 < d → s+d < L → ∀ T ⊆ I, 1 < T.card →
    (∀ j ∈ T, P j s = x ∧ P j (s+d) = y) → T.card*(d+1) ≤ L

theorem expanded_load {I : Finset J} {P : J → ℕ → V} {L b : ℕ}
    (K : ℕ) (base : Profile I P L b) (small : b ≤ L) :
    let Q := fun j => extend K (P j)
    (∀ x s, s < (K+1)*L → ∀ T ⊆ I, (∀ j ∈ T, Q j s = x) → T.card ≤ b) ∧
    ∀ x y s z, 0 < z → s+z < (K+1)*L → ∀ T ⊆ I,
      (∀ j ∈ T, Q j s = x ∧ Q j (s+z) = y) → T.card*z ≤ (K+1)*L := by
  let k := K+1
  have hk : 0 < k := Nat.succ_pos _
  have low (s) (h : s < k*L) : s/k < L :=
    (Nat.div_lt_iff_lt_mul hk).mpr (by rw [Nat.mul_comm]; exact h)
  constructor
  · intro x s hs T sub hx
    exact base.1 x.1 _ (low s hs) T sub (fun j hj => congrArg Prod.fst (hx j hj))
  intro x y s z _hz hsz T sub hit
  have upper := low (s+z) hsz
  have lower := low s ((Nat.le_add_right s z).trans_lt hsz)
  let d := (s+z)/k - s/k
  have dec : s/k+d = (s+z)/k := Nat.add_sub_of_le (Nat.div_le_div_right (Nat.le_add_right s z))
  have off : s%k+z = k*d + (s+z)%k := by
    have h := Nat.div_add_mod (s+z) k
    rw [←dec,Nat.mul_add] at h
    have := Nat.div_add_mod s k
    omega
  refine chain_charge off (Nat.mod_lt _ hk) (lt_of_le_of_lt (Nat.sub_le _ _) upper) ?_ ?_
  · intro _
    exact (base.1 x.1 _ lower T sub (fun j hj => congrArg Prod.fst (hit j hj).1)).trans small
  intro hm hd
  apply base.2 x.1 y.1 (s/k) d hd (by rw [dec];exact upper) T sub hm
  intro j hj
  rw [dec]
  exact ⟨congrArg Prod.fst (hit j hj).1,congrArg Prod.fst (hit j hj).2⟩

/-- Exact scaling with isolated padding. p₁ does not have to divide n. -/
theorem padding (n p₁ L b p C : ℕ) (hp : 0 < p₁) (fits : p₁ ≤ n)
    (load : b*p₁ ≤ C*L*p) :
    let k := n/p₁
    1 ≤ k ∧ k*p₁ + (n-k*p₁) = n ∧ n < 2*k*p₁ ∧ b*n ≤ (2*C)*(k*L)*p := by
  let k := n/p₁
  have hk : 1 ≤ k := Nat.div_pos fits hp
  have ub : n < 2*k*p₁ := by
    apply (Nat.div_lt_iff_lt_mul hp).mp
    change k < _
    omega
  exact ⟨hk,Nat.add_sub_of_le (Nat.div_mul_le_self n p₁),ub,by
    change b*n ≤ 2*C*(k*L)*p
    linarith only [Nat.mul_le_mul_left b ub.le,Nat.mul_le_mul_left (2*k) load]⟩

end BH.Chains
#print axioms BH.Chains.expanded_load
#print axioms BH.Chains.padding
