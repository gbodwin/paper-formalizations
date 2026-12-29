import ApprovedRational
noncomputable section
open scoped Classical
open Finset Matrix
namespace GraphRegularity.Cost

/-- Signed numerator and nonzero signed denominator, each of magnitude at most 2^b.
A sign and an endpoint bit suffice in addition to b bits. -/
def Bits (b : ℕ) (x : ℝ) : Prop :=
  ∃ p q : ℤ, (q:ℝ) ≠ 0 ∧ |(p:ℝ)| ≤ 2^b ∧ |(q:ℝ)| ≤ 2^b ∧ x = p / (q:ℝ)

variable {a b c : ℕ} {x y : ℝ}

theorem onePow (b : ℕ) : (1:ℝ) ≤ 2^b := one_le_pow₀ (by norm_num)
theorem natPow (b : ℕ) : (b:ℝ) ≤ 2^b := by exact_mod_cast (Nat.lt_two_pow_self (n := b)).le

theorem Bits.mono (h : Bits a x) (hl : a ≤ b) : Bits b x := by
  obtain ⟨p,q,hq,hp,hu,rfl⟩ := h
  have l : (2:ℝ)^a ≤ 2^b := pow_le_pow_right₀ (by norm_num) hl
  exact ⟨p,q,hq,hp.trans l,hu.trans l,rfl⟩

theorem Bits.nat {n : ℕ} (hn : n ≤ b) : Bits b n := by
  refine ⟨n,1,by simp,?_,by simpa using onePow b,by simp⟩
  simpa using (Nat.cast_le.mpr hn : (n:ℝ) ≤ b).trans (natPow b)
theorem Bits.zero : Bits b 0 := by simpa using Bits.nat (Nat.zero_le b)
theorem Bits.one : Bits b 1 :=
  ⟨1,1,by simp,by simpa using onePow b,by simpa using onePow b,by simp⟩

theorem Bits.neg (h : Bits a x) : Bits a (-x) := by
  obtain ⟨p,q,hq,hp,hu,rfl⟩ := h
  exact ⟨-p,q,hq,by simpa using hp,hu,by simp [neg_div]⟩
theorem Bits.abs (h : Bits a x) : Bits a |x| := by
  rcases le_total 0 x with g|g
  · rwa [abs_of_nonneg g]
  · rw [abs_of_nonpos g]; exact h.neg
theorem Bits.inv (h : Bits a x) : Bits a x⁻¹ := by
  obtain ⟨p,q,hq,hp,hu,rfl⟩ := h
  by_cases h : (p:ℝ) = 0
  · simpa [h] using (Bits.zero (b := a))
  exact ⟨q,p,h,hu,hp,by rw [inv_div]⟩

theorem product {p q : ℤ} (hp : |(p:ℝ)| ≤ 2^a) (hq : |(q:ℝ)| ≤ 2^b) :
    |((p*q:ℤ):ℝ)| ≤ 2^(a+b) := by
  rw [Int.cast_mul,abs_mul,pow_add]
  exact mul_le_mul hp hq (abs_nonneg _) (by positivity)

theorem Bits.mul (h : Bits a x) (g : Bits b y) : Bits (a+b) (x*y) := by
  obtain ⟨p,q,hq,hp,hu,rfl⟩ := h
  obtain ⟨r,s,hs,hr,hv,rfl⟩ := g
  exact ⟨p*r,q*s,by rw [Int.cast_mul]; exact mul_ne_zero hq hs,
    product hp hr,product hu hv,by simp only [Int.cast_mul,div_mul_div_comm]⟩

theorem Bits.div (h : Bits a x) (g : Bits b y) : Bits (a+b) (x/y) := by
  rw [div_eq_mul_inv]; exact h.mul g.inv

theorem Bits.add (h : Bits a x) (g : Bits b y) : Bits (a+b+1) (x+y) := by
  obtain ⟨p,q,hq,hp,hu,rfl⟩ := h
  obtain ⟨r,s,hs,hr,hv,rfl⟩ := g
  refine ⟨p*s+q*r,q*s,by rw [Int.cast_mul]; exact mul_ne_zero hq hs,?_,
    (product hu hv).trans (pow_le_pow_right₀ (by norm_num) (by omega)),?_⟩
  · rw [Int.cast_add,pow_succ,mul_two]
    exact (abs_add_le _ _).trans (add_le_add (product hp hv) (product hu hr))
  · push_cast; field_simp

theorem Bits.sub (h : Bits a x) (g : Bits b y) : Bits (a+b+1) (x-y) := by
  rw [sub_eq_add_neg]; exact h.add g.neg

theorem Bits.sum {I : Type} [Fintype I] {f : I → ℝ} (h : ∀ i, Bits b (f i)) :
    Bits (Fintype.card I * (b+1)) (∑ i, f i) := by
  suffices ∀ s : Finset I, Bits (s.card*(b+1)) (∑ i ∈ s, f i) by simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact Bits.zero
  | @insert i s hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi]
    exact ((h i).add ih).mono (by rw [add_mul,one_mul]; omega)

def minorBits (n b : ℕ) := n*(n + (n*n+1)*b)

variable {I : Type} [Fintype I]
theorem detBound [DecidableEq I] (A : Matrix I I ℝ) (h : ∀ i j, Bits b (A i j)) :
    Bits (minorBits (Fintype.card I) b) A.det := by
  let n := Fintype.card I
  let w := (n*n+1)*b
  choose p q hq hp hu eq using (fun ij : I × I => h ij.1 ij.2)
  let d := ∏ i, q i
  have hd : (d:ℝ) ≠ 0 := by
    unfold d; rw [Int.cast_prod]; exact prod_ne_zero_iff.mpr fun i _ => hq i
  let z (i j : I) := (∏ k ∈ univ.erase (i,j), q k) * p (i,j)
  have scale (i j : I) : (z i j:ℝ) = d * A i j := by
    unfold z d
    rw [← prod_erase_mul univ q (mem_univ (i,j)),Int.cast_mul,Int.cast_mul]
    have e : A i j = _ := eq (i,j)
    rw [e,mul_assoc,mul_div_cancel₀ _ (hq _)]
  have prodBound (s : Finset (I × I)) : |((∏ i ∈ s, q i : ℤ):ℝ)| ≤ 2^(n*n*b) := by
    rw [Int.cast_prod,abs_prod]
    apply (Finset.prod_le_prod₀ (fun i _ => abs_nonneg (q i:ℝ)) (fun i _ => hu i)).trans
    rw [prod_const,← pow_mul,mul_comm]
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right b
      (by simpa [n] using card_le_univ s))
  let Z := Matrix.of z
  have e : ((Z.det:ℤ):ℝ) = (d:ℝ)^n * A.det := by
    have g : (Int.castRingHom ℝ).mapMatrix Z = (d:ℝ) • A := by ext i j; exact scale i j
    change (Int.castRingHom ℝ) Z.det = _
    rw [RingHom.map_det,g,Matrix.det_smul]
  have bound : |((Z.det:ℤ):ℝ)| ≤ 2^(n*(n+w)) := by
    rw [Matrix.det_apply',Int.cast_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans (b := ∑ _ : Equiv.Perm I, (2:ℝ)^(w*n))
    · apply sum_le_sum
      intro σ _
      rw [Int.cast_mul,abs_mul,Int.cast_prod,abs_prod]
      simp only [Int.cast_id]
      have g : |(((Equiv.Perm.sign σ : ℤˣ):ℤ):ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with t|t <;> simp [t]
      rw [g,one_mul,pow_mul]
      apply le_trans (b := ∏ _ : I, (2:ℝ)^w)
      · apply Finset.prod_le_prod₀ (fun i _ => abs_nonneg _)
        intro i _
        unfold w
        rw [add_mul,one_mul]
        exact product (prodBound _) (hp (σ i,i))
      · simp [n]
    · rw [sum_const,card_univ,Fintype.card_perm,nsmul_eq_mul]
      have l : (n.factorial:ℝ) ≤ (2:ℝ)^(n*n) := by
        rw [pow_mul]
        exact (show (n.factorial:ℝ) ≤ (n:ℝ)^n by exact_mod_cast Nat.factorial_le_pow n).trans
          (pow_le_pow_left₀ (by positivity) (natPow n) _)
      rw [mul_add,pow_add,mul_comm n w]
      exact mul_le_mul_of_nonneg_right l (by positivity)
  refine ⟨Z.det,d^n,by rw [Int.cast_pow]; exact pow_ne_zero n hd,bound,?_,?_⟩
  · rw [Int.cast_pow,abs_pow]
    unfold minorBits
    rw [mul_comm n,pow_mul]
    apply pow_le_pow_left₀ (abs_nonneg _)
    exact (prodBound univ).trans (pow_le_pow_right₀ (by norm_num) (by unfold n; rw [add_mul]; omega))
  · rw [Int.cast_pow,e,mul_div_cancel_left₀ _ (pow_ne_zero n hd)]

end GraphRegularity.Cost
