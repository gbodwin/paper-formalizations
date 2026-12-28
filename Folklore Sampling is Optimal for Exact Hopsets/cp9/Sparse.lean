import ForwardChain
namespace BH.Chains

theorem no_expansion {n p L b : ℕ} (w : WeightedFamily n p L b) :
    Expanded n p (L+1) b := by
  obtain ⟨V,J,inst,G,h,I,P,card,und,bound,adj,cnt,good,inj,pair,vertex⟩ := w
  refine ⟨V,J,inst,orient G h,h,I,P,0,by simpa using card,
    fun _ _ _ e => ⟨e.2,(und _ _ _ e.1).2.1.le⟩,fun v => Nat.lt_succ_of_le (bound v),cnt,?_,inj,
    fun x s hs => vertex x s (Nat.le_of_lt_succ hs),?_⟩
  · intro j hj
    obtain ⟨level,path⟩ := good j hj
    exact ⟨fun i hi => level i (Nat.le_of_lt_succ hi),direct path level adj⟩
  intro x y s z hz hsz T sub hit
  exact (Nat.mul_le_mul_left T.card (Nat.le_succ z)).trans
    (pair x y s z hz (Nat.le_of_lt_succ hsz) T sub hit)

/-- The corrected Appendix A construction. One transition per pair of
consecutive old layers. On the direct branch the chain length is one.
The new number of layers M includes both endpoints. -/
theorem repaired6 (n p t : ℕ) (hp : 1 ≤ p) (ht : 1 ≤ t) (htp : t ≤ p)
    (hpn : p ≤ n) (large : 4096*t ≤ n) :
    ∃ a M b : ℕ, p*t < a^2 ∧ a^2 ≤ 4*p*t ∧ 1 ≤ M ∧
      16*M*a ≤ n ∧ n < 128*M*a ∧ b*n ≤ 384*M*p ∧ Expanded n p M b := by
  let n₁ := min n (2^30*p)
  have bound : 32*((p*t).sqrt+1) ≤ n₁ := by
    let x := (p*t).sqrt+1
    have hi : x^2 ≤ 4*p*t := by
      have h₁ : 1 ≤ (p*t).sqrt := Nat.le_sqrt.mpr (Nat.mul_le_mul hp ht)
      have h₂ := Nat.pow_le_pow_left (show x ≤ 2*(p*t).sqrt by unfold x; omega) 2
      linarith only [h₂,Nat.sqrt_le (p*t)]
    change 32*x ≤ min _ _
    apply le_min
    · by_contra! hn
      linarith only [hi,Nat.mul_le_mul hpn large,Nat.pow_lt_pow_left hn (by decide : (2:ℕ) ≠ 0)]
    · have hx : x ≤ 2*p := by
        by_contra! h
        linarith only [hi,Nat.mul_le_mul_left p htp,Nat.pow_lt_pow_left h (by decide : (2:ℕ) ≠ 0)]
      omega
  obtain ⟨a,L,b,lo,hi,hl,low,upper,_,vtx,w⟩ := repaired1 n₁ p t hp ht bound
  have v := vtx htp
  have low' : 16*(L+1)*a ≤ n₁ := by linarith only [low,Nat.mul_le_mul_right a hl]
  by_cases near : n ≤ 2^30*p
  · have eq : n₁ = n := min_eq_left near
    rw [eq] at low' upper v w
    exact ⟨a,L+1,b,lo,hi,by omega,low',by linarith,by linarith [Nat.zero_le (L*p)],no_expansion w⟩
  have eq : n₁ = 2^30*p := min_eq_right (by omega)
  have small : b ≤ L+1 := by
    apply Nat.le_of_mul_le_mul_right _ hp
    rw [eq] at v
    linarith only [v,Nat.zero_le (b*p),Nat.zero_le (L*p),hp]
  have pos : 0 < n₁ := by omega
  have le : n₁ ≤ n := min_le_left _ _
  obtain ⟨hk,_,hs,load⟩ := padding n n₁ L b p 192 pos le v
  obtain ⟨K,hK⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [hK] at hs load
  have fits := Nat.div_mul_le_self n n₁
  rw [hK] at fits
  refine ⟨a,(K+1)*(L+1),b,lo,hi,Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _),?_,?_,?_,make w K fits small⟩
  · linarith only [Nat.mul_le_mul_left (K+1) low',fits]
  · linarith only [hs,Nat.mul_le_mul_left (K+1) upper.le,Nat.zero_le ((K+1)*a)]
  · linarith only [load,Nat.zero_le ((K+1)*p)]

theorem logarithmic (n p : ℕ) (hp : 1 ≤ p) (hpn : p ≤ n)
    (large : 4096*(p.log2+1) ≤ n) :
    ∃ a M b : ℕ, p*(p.log2+1) < a^2 ∧ a^2 ≤ 4*p*(p.log2+1) ∧ 1 ≤ M ∧
      16*M*a ≤ n ∧ n < 128*M*a ∧ b*n ≤ 384*M*p ∧ Expanded n p M b := by
  exact repaired6 n p _ hp (by omega) ((Nat.log2_lt (by omega : p ≠ 0)).mpr (Nat.lt_two_pow_self)) hpn large

end BH.Chains
#check BH.Chains.logarithmic
#print BH.Chains.Expanded
#print axioms BH.Chains.logarithmic
#print axioms BH.Chains.repaired6
