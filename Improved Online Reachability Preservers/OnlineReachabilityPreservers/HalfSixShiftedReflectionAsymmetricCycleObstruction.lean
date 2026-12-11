import OnlineReachabilityPreservers.HalfSixShiftedReflectionAsymmetricBand

namespace OnlineReachabilityPreservers

private theorem cyclicWidth_complement {L x y : ℕ} (positive : 0 < L) :
    (L - ((x%L + L - y%L)%L))%L = (y%L + L - x%L)%L := by
  let a := x % L
  let b := y % L
  have ha : a < L := Nat.mod_lt _ positive
  have hb : b < L := Nat.mod_lt _ positive
  change (L - ((a + L - b)%L))%L = (b + L - a)%L
  rcases lt_trichotomy a b with less | equal | more
  · have left : a+L-b = L-(b-a) := by omega
    have right : b+L-a = (b-a)+L := by omega
    rw [left, right, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : L-(b-a)<L)]
    congr 1
    omega
  · rw [equal]
    rw [show b+L-b = L by omega, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
  · have left : a+L-b = (a-b)+L := by omega
    have right : b+L-a = L-(a-b) := by omega
    rw [left, right, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : a-b<L)]

private theorem reflectedTailWidth_forward {L a b : ℕ} (positive : 0 < L) :
    ((L-1-b%L)%L+L-a%L)%L = L-1-(a+b)%L := by
  let x := a%L
  let y := b%L
  let z := L-1-y
  have hx : x < L := Nat.mod_lt _ positive
  have hy : y < L := Nat.mod_lt _ positive
  have hz : z < L := by dsimp only [z]; omega
  change (z%L+L-x)%L = L-1-(a+b)%L
  rw [Nat.mod_eq_of_lt hz, Nat.add_mod a b L]
  change (z+L-x)%L = L-1-(x+y)%L
  have aligned : ((x+y)+(z+L-x))%L = L-1 := by
    rw [show x+y+(z+L-x) = (L-1)+L by dsimp only [z]; omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : L-1<L)]
  have r1 := Nat.mod_lt (x+y) positive
  have r2 := Nat.mod_lt (z+L-x) positive
  rw [Nat.add_mod] at aligned
  by_cases wrap : L ≤ (x+y)%L+(z+L-x)%L
  · rw [Nat.mod_eq_sub_mod wrap, Nat.mod_eq_of_lt (by omega :
      (x+y)%L+(z+L-x)%L-L < L)] at aligned
    omega
  · rw [Nat.mod_eq_of_lt (by omega : (x+y)%L+(z+L-x)%L < L)] at aligned
    omega

/-- When the rank gaps are equal and the signs are opposite, the
tail-width certificate is determined by the common reflected sum. -/
theorem signedComparisonTailWidth_eq_reflected_sum {L a b c d : ℕ}
    (positive : 0 < L) (o p : Fin L) (signI signJ : Bool)
    (different : signI ≠ signJ) (forward : a ≤ b) (reverse : c ≤ d) (gap : b-a = d-c) :
    signedComparisonTailWidth o p signI signJ a b c d =
      L-1-((a+o.val)+(d+p.val))%L := by
  cases signI <;> cases signJ <;> simp only [not_true_eq_false, ne_eq, Bool.false_eq_true,
    Bool.true_eq_false, not_false_eq_true] at different
  · simp only [signedComparisonTailWidth, signedComparisonPositiveRanks, Bool.false_eq_true, ite_false, ite_true]
    rw [cyclicWidth_complement positive, reflectedTailWidth_forward positive]
    congr 2
    omega
  · simpa only [signedComparisonTailWidth, signedComparisonPositiveRanks,
      ite_true, Bool.false_eq_true, ite_false] using
        (reflectedTailWidth_forward (a := a+o.val) (b := d+p.val) positive)

private theorem exists_asymmetricBandRepresentative {L x head tail : ℕ}
    (inBlock : x < L) (fits : x ≤ tail ∨ L - x ≤ head) :
    ∃ t : ℤ, -(head : ℤ) ≤ t ∧ t ≤ tail ∧ t ≡ (x : ℤ) [ZMOD (L : ℤ)] := by
  rcases fits with left | right
  · exact ⟨x, by omega, by omega, Int.ModEq.refl _⟩
  · refine ⟨(x : ℤ) - L, by omega, ?_, ?_⟩
    · omega
    · apply Int.modEq_iff_dvd.mpr
      exact ⟨1, by simp⟩

private theorem cyclicDistance_le_of_representative {L δ : ℕ} {z : ℤ}
    (congruent : (δ : ℤ) ≡ z [ZMOD (L : ℤ)]) :
    ((min δ (L - δ) : ℕ) : ℤ) ≤ |z| := by
  obtain ⟨t, eq⟩ := Int.modEq_iff_add_fac.mp congruent
  by_cases sign : 0 ≤ t
  · have nonnegative : 0 ≤ (L : ℤ) * t := mul_nonneg (by positivity) sign
    have zNonneg : 0 ≤ z := by omega
    rw [abs_of_nonneg zNonneg]
    have bound := min_le_left δ (L-δ)
    omega
  · have small : t ≤ -1 := by omega
    have bound : (L : ℤ) * t ≤ - (L : ℤ) := by
      simpa only [mul_neg, mul_one] using mul_le_mul_of_nonneg_left small (show (0:ℤ) ≤ L by positivity)
    have zUpper : z ≤ (δ : ℤ) - L := by omega
    by_cases order : δ ≤ L
    · rw [abs_of_nonpos (by omega : z ≤ 0)]
      have below := min_le_right δ (L-δ)
      omega
    · simp [Nat.sub_eq_zero_of_le (by omega : L ≤ δ)]

/-- Band widths on two sources must pay the cyclic distance of the
sum of their directed differences. Each source may choose its side
independently for each of its two comparisons. -/
theorem asymmetricPairBands_cyclicDistance_le
    {L δ a b c d h₁ t₁ h₂ t₂ : ℕ}
    (bounds : a < L ∧ b < L ∧ c < L ∧ d < L)
    (ab : a ≤ t₁ ∨ L-a ≤ h₁) (bb : b ≤ t₁ ∨ L-b ≤ h₁)
    (cb : c ≤ t₂ ∨ L-c ≤ h₂) (db : d ≤ t₂ ∨ L-d ≤ h₂)
    (congruent : (δ : ℤ) ≡ (a : ℤ) - b + ((c : ℤ) - d) [ZMOD (L : ℤ)]) :
    min δ (L - δ) ≤ h₁ + t₁ + (h₂ + t₂) := by
  obtain ⟨x, xlo, xhi, hx⟩ := exists_asymmetricBandRepresentative bounds.1 ab
  obtain ⟨y, ylo, yhi, hy⟩ := exists_asymmetricBandRepresentative bounds.2.1 bb
  obtain ⟨u, ulo, uhi, hu⟩ := exists_asymmetricBandRepresentative bounds.2.2.1 cb
  obtain ⟨v, vlo, vhi, hv⟩ := exists_asymmetricBandRepresentative bounds.2.2.2 db
  have compatible : (δ : ℤ) ≡ x - y + (u - v) [ZMOD (L : ℤ)] := congruent.trans (((hx.sub hy).add (hu.sub hv)).symm)
  have least := cyclicDistance_le_of_representative compatible
  have greatest : |x - y + (u-v)| ≤ (h₁ : ℤ) + t₁ + (h₂ + t₂) := abs_le.mpr ⟨by omega, by omega⟩
  have bound := least.trans greatest
  omega

/-- On a four-cycle, when both endpoints of each edge cover the same
residue, the sum of the four head and tail widths is at least twice
the cyclic distance of the alternating residue sum. -/
theorem asymmetricFourCycleBands_cyclicDistance_le
    {L δ a b c d h₀ t₀ h₁ t₁ h₂ t₂ h₃ t₃ : ℕ}
    (bounds : a < L ∧ b < L ∧ c < L ∧ d < L)
    (a0 : a ≤ t₀ ∨ L-a ≤ h₀) (b0 : b ≤ t₀ ∨ L-b ≤ h₀)
    (a1 : a ≤ t₁ ∨ L-a ≤ h₁) (c1 : c ≤ t₁ ∨ L-c ≤ h₁)
    (c2 : c ≤ t₂ ∨ L-c ≤ h₂) (d2 : d ≤ t₂ ∨ L-d ≤ h₂)
    (b3 : b ≤ t₃ ∨ L-b ≤ h₃) (d3 : d ≤ t₃ ∨ L-d ≤ h₃)
    (congruent : (δ : ℤ) ≡ (a : ℤ) - b + ((d : ℤ) - c) [ZMOD (L : ℤ)]) :
    2 * min δ (L - δ) ≤ h₀ + t₀ + (h₁ + t₁) + (h₂ + t₂) + (h₃ + t₃) := by
  have even := asymmetricPairBands_cyclicDistance_le
    ⟨bounds.1, bounds.2.1, bounds.2.2.2, bounds.2.2.1⟩ a0 b0 d2 c2 congruent
  have congruent' : (δ : ℤ) ≡ (a : ℤ) - c + ((d : ℤ) - b) [ZMOD (L : ℤ)] := by
    convert congruent using 1; ring
  have odd := asymmetricPairBands_cyclicDistance_le
    ⟨bounds.1, bounds.2.2.1, bounds.2.2.2, bounds.2.1⟩ a1 c1 d3 b3 congruent'
  omega


private theorem asymmetricBand_fits_of_representative {L x head tail : ℕ} {t : ℤ}
    (block : x < L) (lower : -(head : ℤ) ≤ t) (upper : t ≤ tail)
    (congruent : (x : ℤ) ≡ t [ZMOD (L : ℤ)]) :
    x ≤ tail ∨ L-x ≤ head := by
  obtain ⟨k, eq⟩ := Int.modEq_iff_add_fac.mp congruent
  by_cases nonneg : 0 ≤ k
  · left
    have product : 0 ≤ (L : ℤ)*k := mul_nonneg (by positivity) nonneg
    omega
  · right
    have product : (L : ℤ)*k ≤ -(L : ℤ) := by
      simpa only [mul_neg, mul_one] using
        mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) (show 0 ≤ (L : ℤ) by positivity)
    omega

/-- When the reflected rank sums agree, any feasible aligned boundary
places the same cyclic residue in the head or tail window. -/
theorem reflectedBoundary_fits_of_equal_sum {L total h head tail : ℕ}
    (positive : 0 < L) (aligned : h % L = L-1)
    (left : h ≤ total + tail) (right : total ≤ h + head) :
    let x := L-1-total%L
    x ≤ tail ∨ L-x ≤ head := by
  let x := L-1-total%L
  have fit := Nat.mod_lt total positive
  have bound : x < L := by dsimp only [x]; omega
  apply asymmetricBand_fits_of_representative bound (t := (h : ℤ) - total) (by omega) (by omega)
  have first : ((L-1 : ℕ) : ℤ) ≡ (h : ℤ) [ZMOD (L : ℤ)] := by
    apply Int.natCast_modEq_iff.mpr
    change (L-1)%L = h%L
    rw [aligned, Nat.mod_eq_of_lt (by omega : L-1<L)]
  have second : ((total%L : ℕ) : ℤ) ≡ (total : ℤ) [ZMOD (L : ℤ)] := by
    apply Int.natCast_modEq_iff.mpr
    exact Nat.mod_modEq total L
  have residue : (x : ℤ) = ((L-1 : ℕ) : ℤ) - ((total%L : ℕ) : ℤ) := by dsimp only [x]; omega
  rw [residue]
  exact first.sub second


/-- For opposite signs and equal ordered gaps, the common reflected
residue alone decides whether the asymmetric band accepts the case. -/
theorem halfSixOppositeCaseFitsAsymmetricBand_iff_of_equal_gap {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (origin : Fin r → Fin L) (sign : Fin r → Bool)
    (head tail : Fin r → ℕ) (i j : Fin r) (x y : Fin n) (positive : 0 < L)
    (different : sign i ≠ sign j)
    (forward : (rows i).idxOf x ≤ (rows i).idxOf y)
    (reverse : (rows j).idxOf y ≤ (rows j).idxOf x)
    (gap : (rows i).idxOf y - (rows i).idxOf x = (rows j).idxOf x - (rows j).idxOf y) :
    let r := L-1-(((rows i).idxOf x + (origin i).val) + ((rows j).idxOf x + (origin j).val)) % L
    halfSixOppositeCaseFitsAsymmetricBand rows origin sign head tail (i,j,x,y) ↔
      r ≤ tail i ∨ L-r ≤ head i := by
  let a := (rows i).idxOf x
  let b := (rows i).idxOf y
  let c := (rows j).idxOf y
  let d := (rows j).idxOf x
  let total := (a+(origin i).val)+(d+(origin j).val)
  let finish := (b+(origin i).val)+(c+(origin j).val)
  let residue := L-1-total%L
  have sums : finish = total := by dsimp only [finish,total,a,b,c,d]; omega
  have residue_lt : residue < L := by dsimp only [residue]; omega
  have width := signedComparisonTailWidth_eq_reflected_sum positive
    (origin i) (origin j) (sign i) (sign j) different forward reverse gap
  change L ≤ head i + tail i ∨
    (b-a=d-c ∧
      (signedComparisonTailWidth (origin i) (origin j) (sign i) (sign j) a b c d ≤ tail i ∨
        L-signedComparisonTailWidth (origin i) (origin j) (sign i) (sign j) a b c d ≤ head i)) ∨
    halfSixOppositeCaseFitsAsymmetricReflection rows origin sign head tail (i,j,x,y) ↔
    residue ≤ tail i ∨ L-residue ≤ head i
  rw [width]
  change L ≤ head i+tail i ∨
    (b-a=d-c ∧ (residue ≤ tail i ∨ L-residue ≤ head i)) ∨
    halfSixOppositeCaseFitsAsymmetricReflection rows origin sign head tail (i,j,x,y) ↔ _
  constructor
  · rintro (saturated | ⟨_,near⟩ | aligned)
    · omega
    · exact near
    · have numeric : 0 < (total+tail i+1)/L ∧ finish ≤ L*((total+tail i+1)/L)-1+head i := aligned.2
      obtain ⟨boundary, modEq, left, right⟩ :=
        (exists_aligned_reflectionRank_with_independent_errors_iff positive).2 numeric
      rw [sums] at right
      exact reflectedBoundary_fits_of_equal_sum positive modEq left right
  · exact fun near => Or.inr (Or.inl ⟨gap,near⟩)

end OnlineReachabilityPreservers
