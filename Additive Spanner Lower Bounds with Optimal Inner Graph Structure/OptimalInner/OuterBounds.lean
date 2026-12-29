import OptimalInner.ArcCount

/-! Theorem 4.1, quantitative part for the cofinal two-parameter range
r ≥ 4, a ≥ 8r. Round half-integral lower endpoints up and keep both
endpoints when integral. All bounds below are uniform in a and r. -/
namespace OptimalInner.Outer

def alphabet (r : ℤ) : Finset ℤ := Finset.Icc ((r+1)/2) r
def dirs (r : ℤ) : Finset (ℤ × ℤ) := alphabet r ×ˢ alphabet r

variable {r a : ℤ}

theorem alphabet_iff {w : ℤ} : w ∈ alphabet r ↔ allowed r w := by
  rw [alphabet,Finset.mem_Icc]
  unfold allowed
  omega

theorem valid_dirs (r : ℤ) : Valid r (dirs r) := by
  intro z h
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp h
  exact ⟨alphabet_iff.mp hx,alphabet_iff.mp hy⟩

theorem alphabet_size (hr : 4 ≤ r) :
    r ≤ 2*(alphabet r).card ∧ ((alphabet r).card : ℤ) ≤ r := by
  rw [alphabet,Int.card_Icc]
  omega

theorem unstriped_paths (hr : 4 ≤ r) (ha : 8*r ≤ a) :
    a^2*r^4 ≤ 4096*((family a r (dirs r)).card : ℤ) ∧
    ((family a r (dirs r)).card : ℤ) ≤ a^2*r^4 := by
  obtain ⟨lo,up⟩ := family_bounds (by omega) ha (valid_dirs r)
  have rp : 0 ≤ r := by omega
  have ap : 0 ≤ a := by omega
  have rr : 16 ≤ r^2 := by nlinarith
  have b : a ≤ 8*((a/4).toNat : ℤ) := by omega
  have c : r^2 ≤ 16*((r^2/8).toNat : ℤ) := by omega
  obtain ⟨d,e⟩ := alphabet_size hr
  have d' : r ≤ 2*((alphabet r).card : ℤ) := by omega
  have t : ((r^2/8).toNat : ℤ) ≤ r^2 := by omega
  have lo' := Int.ofNat_le.mpr lo
  have up' := Int.ofNat_le.mpr up
  have dirsz : (dirs r).card = (alphabet r).card * (alphabet r).card := Finset.card_product ..
  rw [dirsz] at lo' up'
  simp only [Nat.cast_mul, Int.toNat_of_nonneg ap] at lo' up'
  constructor
  · have h₁ := mul_le_mul b (mul_le_mul b c (sq_nonneg _) (ap.trans b))
      (mul_nonneg ap (sq_nonneg _)) (ap.trans b)
    have h₂ := mul_le_mul d' d' rp (rp.trans d')
    have h₃ := mul_le_mul h₁ h₂ (mul_nonneg rp rp)
      ((mul_nonneg ap (mul_nonneg ap (sq_nonneg _))).trans h₁)
    linarith only [lo',h₃]
  · have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t ap) ap
    have h₂ := mul_le_mul e e (Int.natCast_nonneg _) rp
    have h₃ := mul_le_mul h₁ h₂ (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
      (mul_nonneg ap (mul_nonneg ap (sq_nonneg _)))
    linarith only [up',h₃]

theorem vertices_exact (hr : 4 ≤ r) (ha : 8*r ≤ a) :
    ((vertices a r).card : ℤ) = 2*a^3*r := by
  have ap : 0 ≤ a := by omega
  rw [vertex_count]
  simp only [Nat.cast_mul,Nat.cast_ofNat,Int.toNat_of_nonneg ap,
    Int.toNat_of_nonneg (mul_nonneg ap (show 0 ≤ r by omega))]
  ring

theorem floor_steps (hr : 4 ≤ r) (ha : 8*r ≤ a) :
    a ≤ 8*r*((a/(4*r)).toNat : ℤ) := by
  have hp : 0 < 4*r := by omega
  have he : a < (a/(4*r)+1)*(4*r) :=
    (Int.ediv_lt_iff_lt_mul hp).mp (by omega)
  rw [Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) hp.le)]
  linarith

theorem unstriped_edges (hr : 4 ≤ r) (ha : 8*r ≤ a) :
    a^3*r^2 ≤ 32768*((undirected a r (dirs r)).card : ℤ) ∧
    ((undirected a r (dirs r)).card : ℤ) ≤ 2*a^3*r^2 := by
  obtain ⟨h₁,h₂⟩ := unstriped (by omega) ha (A := alphabet r) (fun _ h => alphabet_iff.mp h)
  have low := Int.ofNat_le.mpr h₁
  have high := Int.ofNat_le.mpr h₂
  simp only [Nat.cast_mul, vertices_exact hr ha] at low high
  have rb := (alphabet_size hr).2
  have rp : 0 < r := by omega
  have ap : 0 ≤ a := by omega
  have edges := Int.natCast_nonneg (undirected a r (dirs r)).card
  have ce := mul_le_mul_of_nonneg_left rb edges
  have ve := mul_le_mul_of_nonneg_left rb (show 0 ≤ 2*a^3*r by
    exact mul_nonneg (mul_nonneg (by decide) (pow_nonneg ap _)) rp.le)
  change ((family a r (dirs r)).card : ℤ) * _ ≤
    ((undirected a r (dirs r)).card : ℤ) * _ at low
  change ((undirected a r (dirs r)).card : ℤ) ≤ _ at high
  constructor
  · have h₃ := mul_le_mul_of_nonneg_right (unstriped_paths hr ha).1 ap
    have h₄ := mul_le_mul_of_nonneg_left (floor_steps hr ha)
      (Int.natCast_nonneg (family a r (dirs r)).card)
    have h₅ := mul_le_mul_of_nonneg_left (low.trans ce) rp.le
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos rp)
    linarith only [h₃,h₄,h₅]
  · linarith only [high,ve]

end OptimalInner.Outer
