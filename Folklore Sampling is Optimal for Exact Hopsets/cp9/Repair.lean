import WeightedFamily
namespace BH
/-- Corrected L1. For t=ceil(log n), p from t to c*n²/t gives the
printed scale and load. For p<t the additive one in load is essential. -/
theorem repaired1 (n p t : ℕ) (hp : 1 ≤ p) (ht : 1 ≤ t)
    (big : 32*((p*t).sqrt+1) ≤ n) :
    ∃ a L b : ℕ, p*t < a^2 ∧ a^2 ≤ 4*p*t ∧
      1 ≤ L ∧ L*(32*a) ≤ n ∧ n < L*(64*a) ∧
      b*n ≤ n+64*L*p ∧ (t ≤ p → b*n ≤ 192*L*p) ∧ WeightedFamily n p L b := by
  let a := (p*t).sqrt+1
  let b := p/a+1
  have ha : 0 < a := Nat.succ_pos _
  have lo : p*t < a^2 := by rw [pow_two]; exact Nat.lt_succ_sqrt _
  have hi : a^2 ≤ 4*p*t := by
    have h₁ : 1 ≤ (p*t).sqrt := Nat.le_sqrt.mpr (Nat.mul_le_mul hp ht)
    have h₂ := Nat.pow_le_pow_left (show a ≤ 2*(p*t).sqrt by unfold a; omega) 2
    linarith only [h₂,Nat.sqrt_le (p*t)]
  have hb : b ≤ a := Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul ha).mpr
    ((Nat.le_mul_of_pos_right _ ht).trans_lt (by simpa [pow_two] using lo)))
  have cnt : p ≤ a*b := (Nat.lt_mul_div_succ p ha).le
  let B := 32*a
  have hB : 0 < B := by unfold B; omega
  let k := (n/B).log2
  let L := 2^k
  have hq : 0 < n/B := Nat.div_pos big hB
  have hl : L*B ≤ n := (Nat.le_div_iff_mul_le hB).mp (Nat.log2_self_le hq.ne')
  have hlp : 0 < L := Nat.two_pow_pos _
  have hhi : n < L*(64*a) := by
    have eq : L*(64*a) = L*2*B := by unfold B; ring
    rw [eq]
    apply (Nat.div_lt_iff_lt_mul hB).mp
    unfold L k
    rw [← pow_succ]
    exact Nat.lt_log2_self
  have load : b*n ≤ n+64*L*p := by
    unfold b
    linarith only [Nat.mul_le_mul_left (p/a) hhi.le, Nat.mul_le_mul_left (64*L) (Nat.div_mul_le_self p a)]
  refine ⟨a,L,b,lo,hi,hlp,hl,hhi,load,?_,?_⟩
  · intro htp
    have high : a ≤ 2*p := by
      by_contra! h
      linarith only [hi,Nat.mul_le_mul_left p htp,Nat.pow_lt_pow_left h (by decide : (2:ℕ) ≠ 0)]
    linarith only [load,hhi,Nat.mul_le_mul_left L high]
  let N := (L+1)*(2*(8*a))
  have hsize : N ≤ n := by
    unfold B at hl
    unfold N
    linarith only [hl,Nat.mul_le_mul_right a hlp]
  let V := (Fin (L+1) × Fin (2*(8*a))) ⊕ Fin (n-N)
  let h : V → ℕ := Sum.elim (fun v => v.1.val) (fun _ => 0)
  let r : V → ℕ := Sum.elim (fun v => v.2.val) (fun _ => 0)
  have hh : ∀ v, h v ≤ 2^k := by
    rintro (⟨i,x⟩|_)
    · exact Nat.le_of_lt_succ i.isLt
    · exact Nat.zero_le _
  have full : ∀ i ≤ 2^k, ∀ x < 2*(8*a), ∃ v, h v = i ∧ r v = x := by
    intro i hi x hx
    exact ⟨Sum.inl (⟨i,Nat.lt_succ_of_le hi⟩,⟨x,hx⟩),rfl,rfl⟩
  have card : Fintype.card V = n := by
    simp only [V,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    exact Nat.add_sub_of_le hsize
  have inj : ∀ u v, 0 < h u → h u = h v → r u = r v → u=v := by
    rintro (⟨i,x⟩|u) (⟨j,z⟩|v) hp he hr
    · have hi : i = j := Fin.ext he
      have hx : x = z := Fin.ext hr
      rw [hi,hx]
    · change 0 < i.val at hp
      change i.val = 0 at he
      omega
    · exact False.elim ((lt_irrefl 0) hp)
    · exact False.elim ((lt_irrefl 0) hp)
  have fam := weighted_family a b k p cnt hb h r hh inj full
  rw [card] at fam
  exact fam
end BH
#check BH.repaired1
#print BH.WeightedFamily
#print BH.UniqueWeighted
#print axioms BH.repaired1
