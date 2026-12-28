import Family
namespace BH
open Sample
/-- Take t of order log n. B is of order p^(3/4) t. -/
theorem lemma7 (n p t : ℕ) (hp : 1 ≤ p) (ht : 1 ≤ t)
    (big : 16*(8*Side p)^3*t ≤ n) :
    let B := 16*(8*Side p)^3*t
    10*p < (Side p)^4 ∧ (Side p)^4 ≤ 160*p ∧
      ∃ L : ℕ, 1 ≤ L ∧ L*B ≤ n ∧ n < 2*L*B ∧ Family n p L := by
  have hs : 10*p < (Side p)^4 := by
    convert side_large p using 1
    ring
  refine ⟨hs,side_small p hp,?_⟩
  let w := 8*Side p
  let B := 16*w^3*t
  have hw : 0 < w := by
    have : 0 < Side p := Nat.succ_pos _
    unfold w
    positivity
  have hB : 0 < B := by unfold B; positivity
  let k := (n/B).log2
  let L := 2^k
  have hq : 0 < n/B := Nat.div_pos big hB
  have hl : L ≤ n/B := Nat.log2_self_le hq.ne'
  have hlp : 0 < L := Nat.two_pow_pos _
  have hhi : n < (L*2)*B := by
    apply (Nat.div_lt_iff_lt_mul hB).mp
    unfold L k
    rw [← pow_succ]
    exact Nat.lt_log2_self
  let N := (L+1)*(2*w*(4*w*w))
  have hsize : N ≤ n := by
    have hh := (Nat.le_div_iff_mul_le hB).mp hl
    have small : L*(16*w^3) ≤ n := (Nat.mul_le_mul_left L (Nat.le_mul_of_pos_right _ ht)).trans hh
    unfold N
    linarith only [small,Nat.mul_le_mul_right (w^3) hlp]
  let V := (Fin (L+1) × Fin (2*w) × Fin (4*w*w)) ⊕ Fin (n-N)
  let h : V → ℕ := Sum.elim (fun v => v.1.val) (fun _ => 0)
  let r : V → ℕ := Sum.elim (fun v => v.2.1.val) (fun _ => 0)
  let y : V → ℤ := Sum.elim (fun v => (v.2.2.val:ℤ)) (fun _ => 0)
  have hh : ∀ v, h v ≤ 2^k := by
    rintro (⟨i,a,b⟩|_)
    · exact Nat.le_of_lt_succ i.isLt
    · exact Nat.zero_le _
  have full : ∀ i ≤ 2^k, ∀ x < 2*w, ∀ z : ℤ, 0 ≤ z → z < 4*(w:ℤ)*w →
      ∃ v, h v = i ∧ r v = x ∧ y v = z := by
    intro i hi x hx z hz hz'
    have hs : z.toNat < 4*w*w := by
      have : (z.toNat:ℤ) < 4*(w:ℤ)*w := by rw [Int.toNat_of_nonneg hz]; exact hz'
      exact_mod_cast this
    exact ⟨Sum.inl (⟨i,Nat.lt_succ_of_le hi⟩,⟨x,hx⟩,⟨z.toNat,hs⟩),rfl,rfl,Int.toNat_of_nonneg hz⟩
  have card : Fintype.card V = n := by
    simp only [V,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    exact Nat.add_sub_of_le hsize
  have inj : ∀ u v, 0 < h u → h u = h v → r u = r v → y u = y v → u=v := by
    rintro (⟨i,x,b⟩|u) (⟨j,z,c⟩|v) hp he hr hy 
    · have hi : i = j := Fin.ext he
      have hx : x = z := Fin.ext hr
      have hb : b = c := Fin.ext (Int.ofNat_inj.mp hy)
      rw [hi,hx,hb]
    · change 0 < i.val at hp
      change i.val = 0 at he
      omega
    · exact False.elim ((lt_irrefl 0) hp)
    · exact False.elim ((lt_irrefl 0) hp)
  refine ⟨L,hlp,(Nat.le_div_iff_mul_le hB).mp hl,by rw [Nat.mul_comm 2]; exact hhi,?_⟩
  have grid := family_grid (Side p) k p (by omega) h r y hh inj full
  rw [card] at grid
  exact grid
/-- Explicit small-budget regime. t may be the ceiling of log n. -/
theorem lemma7_regime (n p t : ℕ) (hp : 1 ≤ p) (ht : 1 ≤ t)
    (small : 1310720*p*t ≤ n) :
    let B := 16*(8*Side p)^3*t
    10*p < (Side p)^4 ∧ (Side p)^4 ≤ 160*p ∧
      ∃ L : ℕ, 1 ≤ L ∧ L*B ≤ n ∧ n < 2*L*B ∧ Family n p L := by
  apply lemma7 n p t hp ht
  have ub : (Side p)^3 ≤ 160*p := by
    apply le_trans _ (side_small p hp)
    rw [show (4:ℕ) = 3+1 by rfl,pow_succ]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  linarith only [small,Nat.mul_le_mul_right t ub]
end BH
#print axioms BH.lemma7_regime
#check BH.lemma7
#print BH.Family
#print BH.UniqueRoute
#print axioms BH.lemma7
