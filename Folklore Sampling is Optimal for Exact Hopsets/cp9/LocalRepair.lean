import Sparse
namespace BH

def scaleParam (n p : ℕ) := min p (n.log2+1)

theorem scale_bounds {n p : ℕ} (hp : 1 ≤ p) :
    1 ≤ scaleParam n p ∧ scaleParam n p ≤ p ∧
    (p ≤ n.log2+1 → p*scaleParam n p = p^2) ∧
    (n.log2+1 ≤ p → p*scaleParam n p = p*(n.log2+1)) := by
  unfold scaleParam
  rw [pow_two]
  exact ⟨by omega,min_le_left _ _,fun h => by rw [min_eq_left h], fun h => by rw [min_eq_right h]⟩

/-- The original vertex load forces a minimum layer count, even on one nonempty path. -/
theorem necessary_layers {p n b M C : ℕ} (used : 1 ≤ b) (load : b*n ≤ C*M*p) :
    n ≤ C*M*p := (Nat.le_mul_of_pos_left n used).trans load

theorem local1 (n p : ℕ) (hp : 1 ≤ p) (fit : 4096*p*(n.log2+1) ≤ n^2) :
    ∃ a L b : ℕ, p*scaleParam n p < a^2 ∧ a^2 ≤ 4*p*scaleParam n p ∧
      1 ≤ L ∧ L*(32*a) ≤ n ∧ n < L*(64*a) ∧
      b*n ≤ 192*L*p ∧ WeightedFamily n p L b := by
  let t := scaleParam n p
  obtain ⟨ht,le,_⟩ := scale_bounds (n:=n) hp
  have h₁ : 1 ≤ (p*t).sqrt := Nat.le_sqrt.mpr (Nat.mul_le_mul hp ht)
  have h₂ := Nat.pow_le_pow_left (show (p*t).sqrt+1 ≤ 2*(p*t).sqrt by omega) 2
  have h₃ : 4096*p*t ≤ n^2 := (Nat.mul_le_mul_left (4096*p) (min_le_right _ _)).trans fit
  have bound : 32*((p*t).sqrt+1) ≤ n := by
    by_contra! h
    linarith only [h₂,Nat.sqrt_le (p*t),h₃,Nat.pow_lt_pow_left h (by decide : (2:ℕ) ≠ 0)]
  obtain ⟨a,L,b,lo,hi,len,l,u,_,load,fam⟩ := repaired1 n p t hp ht bound
  exact ⟨a,L,b,lo,hi,len,l,u,load le,fam⟩

theorem local6 (n p : ℕ) (hp : 1 ≤ p) (hpn : p ≤ n)
    (large : 4096*(n.log2+1) ≤ n) :
    ∃ a M b : ℕ, p*scaleParam n p < a^2 ∧ a^2 ≤ 4*p*scaleParam n p ∧ 1 ≤ M ∧
      16*M*a ≤ n ∧ n < 128*M*a ∧ b*n ≤ 384*M*p ∧ Chains.Expanded n p M b := by
  obtain ⟨ht,le,_⟩ := scale_bounds (n:=n) hp
  exact Chains.repaired6 n p _ hp ht le hpn ((Nat.mul_le_mul_left _ (min_le_right _ _)).trans large)

/-- The source application needs twice the budget in paths. The dense
alternative is exactly where the desired lower bound follows from D ≥ 1. -/
theorem supply (n p : ℕ) (hp : 1 ≤ p) :
    n^2 < 8192*p*(n.log2+1) ∨
    ∃ L b : ℕ, 1 ≤ L ∧ n^2 ≤ 32768*p*(n.log2+1)*L^2 ∧ WeightedFamily n (2*p) L b := by
  by_cases h : n^2 < 8192*p*(n.log2+1)
  · exact Or.inl h
  obtain ⟨a,L,b,_,hi,len,_,ub,_,fam⟩ := local1 n (2*p) (by omega) (by linarith only [h])
  have h₁ : a^2 ≤ 4*(2*p)*(n.log2+1) := hi.trans (Nat.mul_le_mul_left _ (min_le_right _ _))
  exact Or.inr ⟨L,b,len,by linarith only [Nat.pow_le_pow_left ub.le 2,Nat.mul_le_mul_right (L^2) h₁],fam⟩
end BH
#check BH.local1
#check BH.local6
#check BH.supply
#print axioms BH.local1
#print axioms BH.local6
#print axioms BH.necessary_layers
#print axioms BH.scale_bounds
#print axioms BH.supply
