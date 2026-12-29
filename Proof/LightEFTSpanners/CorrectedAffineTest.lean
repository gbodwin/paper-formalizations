import LightEFTSpanners.CorrectedDeterminantLimit

/-! Gap test for lists of affine inequalities. Coordinate t is
homogeneous. Every input row r means r · z ≥ 0 with z t = 1. -/
namespace LightEFTSpanners.StrictLP
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]

def eval (r : I → ℤ) (z : I → ℚ) : ℚ := liftQ r ⬝ᵥ z

@[simp] theorem eval_single (t : I) (c : ℤ) (z : I → ℚ) :
    eval (Pi.single t c) z = (c:ℚ) * z t := by
  have he : liftQ (Pi.single t c) = Pi.single t (c:ℚ) := by
    ext i
    by_cases h : i = t <;> simp [liftQ,h]
  rw [eval,he,single_dotProduct]

omit [DecidableEq I] in
@[simp] theorem eval_sub (r s : I → ℤ) (z : I → ℚ) :
    eval (r-s) z = eval r z - eval s z := by simp [eval,sub_dotProduct]
omit [DecidableEq I] in
@[simp] theorem eval_add (r s : I → ℤ) (z : I → ℚ) :
    eval (r+s) z = eval r z + eval s z := by simp [eval,add_dotProduct]
omit [DecidableEq I] in
@[simp] theorem eval_zero (z : I → ℚ) : eval 0 z = 0 := by simp [eval]
omit [DecidableEq I] in
@[simp] theorem eval_mul (c : ℤ) (r : I → ℤ) (z : I → ℚ) :
    eval (c • r) z = (c:ℚ)*eval r z := by rw [eval,lift_mul,smul_dotProduct,smul_eq_mul,eval]
omit [DecidableEq I] in
@[simp] theorem eval_sum {A : Type} (s : Finset A) (f : A → I → ℤ) (z : I → ℚ) :
    eval (∑ i ∈ s, f i) z = ∑ i ∈ s, eval (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih => rw [sum_insert h,sum_insert h,eval_add,ih]

def Within (rs : List (I → ℤ)) (z : I → ℚ) (δ : ℚ) :=
  ∀ r ∈ rs, -δ ≤ eval r z

def Narrow (rs : List (I → ℤ)) (A : ℕ) :=
  ∀ r ∈ rs, ∀ i, |r i| ≤ (A:ℤ)

def relax (t : I) (D : ℕ) (r : I → ℤ) := (D:ℤ) • r + Pi.single t (1:ℤ)
def rows (t : I) (D : ℕ) (rs : List (I → ℤ)) :=
  Pi.single t (1:ℤ) :: rs.map (relax t D)
def system (t : I) (D : ℕ) (rs : List (I → ℤ)) :
    Fin (rs.length+1) → I → ℤ :=
  fun j => (rows t D rs).get ⟨j.val,by simpa [rows] using j.isLt⟩

theorem strict_rows (t : I) (D : ℕ) (rs : List (I → ℤ)) (z : I → ℚ) :
    Strict (system t D rs) z ↔ 0 < z t ∧ ∀ r ∈ rs, 0 < (D:ℚ)*eval r z + z t := by
  have he : Strict (system t D rs) z ↔ ∀ v ∈ rows t D rs, 0 < eval v z := by
    constructor
    · intro h v hv
      obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hv
      exact h ⟨j.val,by simpa [rows] using j.isLt⟩
    · intro h i
      exact h _ (List.get_mem _ ⟨i.val,by simpa [rows] using i.isLt⟩)
  rw [he]
  simp only [rows,List.forall_mem_cons,List.forall_mem_map,relax,eval_add,eval_single,eval_mul,Int.cast_one,Int.cast_natCast,one_mul]

def radius (A D : ℕ) := D*A+2
def exponent (I : Type) [Fintype I] (A D : ℕ) :=
  Fintype.card I + ((radius A D + 1).log2+1)*2

def test (is : List I) (t : I) (A D : ℕ) (rs : List (I → ℤ)) :=
  loop is (List.finRange (rs.length+1)) (limit (Fintype.card I) (exponent I A D))
    (cacheRows is (List.finRange (rs.length+1)) (system t D rs))

variable {t : I} {is : List I} {rs : List (I → ℤ)} {A D : ℕ} {z : I → ℚ}

theorem test_sound (hd : 0 < D) (h : test is t A D rs = true) :
    ∃ y, y t = 1 ∧ Within rs y (1/D) := by
  rw [test,cacheRows_eq] at h
  obtain ⟨x,hx⟩ := loop_sound h
  obtain ⟨ht,hr⟩ := (strict_rows t D rs x).mp hx
  refine ⟨(x t)⁻¹ • x,by simp [ht.ne'],?_⟩
  intro r hm
  have hh := hr r hm
  rw [eval,dotProduct_smul,smul_eq_mul,← eval,← div_eq_inv_mul,← neg_div]
  apply (div_le_div_iff₀ (by positivity) ht).mpr
  linarith

omit [DecidableEq I] in
theorem size_sq {K : ℕ} (hb : ∀ i, |z i| ≤ (K:ℚ)+1) :
    sq z ≤ 2^(Fintype.card I + ((K+1).log2+1)*2) := by
  have hk : (K:ℚ)+1 ≤ 2^((K+1).log2+1) := by exact_mod_cast (Nat.lt_log2_self (n:=K+1)).le
  have hi : (Fintype.card I:ℚ) ≤ 2^Fintype.card I := by exact_mod_cast Nat.lt_two_pow_self.le
  rw [pow_add,pow_mul]
  exact (sq_le hb).trans (mul_le_mul hi (pow_le_pow_left₀ (by positivity) hk _) (by positivity)
    (by positivity))


theorem simplex_of_exact (hw : Narrow rs A) (ht : z t = 1)
    (hz : ∀ i, |z i| ≤ 1) (hr : Within rs z 0) :
    Simplex (system t D rs) (exponent I A D) := by
  let K : ℚ := radius A D
  have hk : K = (D:ℚ)*A+2 := by simp [K,radius]
  have hp : 0 < K := by rw [hk]; positivity
  let x := K • z
  have hx : x t = K := by simp [x,ht]
  have hb (i : I) : |x i| ≤ K := by
    rw [show x i = K*z i by rfl,abs_mul,abs_of_pos hp]
    exact mul_le_of_le_one_right hp.le (hz i)
  have hn (r) (hm : r ∈ rs) : 0 ≤ (D:ℚ)*eval r x := by
    have hh := hr r hm
    rw [neg_zero] at hh
    rw [show eval r x = K * eval r z by rw [eval,eval]; exact dotProduct_smul _ _ _]
    exact mul_nonneg (by positivity) (mul_nonneg hp.le hh)
  refine ⟨x,(strict_rows _ _ _ _).mpr ⟨by rwa [hx],fun r hm =>
    add_pos_of_nonneg_of_pos (hn r hm) (by rwa [hx])⟩,
    size_sq (K:=radius A D) (fun i => (hb i).trans (le_add_of_nonneg_right zero_le_one)),?_⟩
  intro j
  have ht' : K ≤ (x + Pi.single j 1 : I → ℚ) t := by
    rw [Pi.add_apply,hx]
    by_cases he : t = j <;> simp [he]
  constructor
  · apply (strict_rows _ _ _ _).mpr
    refine ⟨hp.trans_le ht',?_⟩
    intro r hm
    have hlow : -(A:ℚ) ≤ (r j:ℚ) := by exact_mod_cast (abs_le.mp (hw r hm j)).1
    have he : eval r (x + Pi.single j 1) = eval r x + (r j:ℚ) := by
      rw [eval,dotProduct_add,dotProduct_single,mul_one]; rfl
    rw [he]
    linarith [mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg (α:=ℚ) D),hn r hm]
  · apply size_sq (K:=radius A D)
    intro i
    rw [Pi.add_apply]
    apply (abs_add_le _ _).trans
    exact add_le_add (hb i) (by by_cases he : i = j <;> simp [he])

theorem test_complete (hw : Narrow rs A) (ht : z t = 1)
    (hz : ∀ i, |z i| ≤ 1) (hr : Within rs z 0) (is : List I) (D : ℕ) :
    test is t A D rs = true := by
  let _ : Nonempty I := ⟨t⟩
  rw [test,cacheRows_eq]
  exact loop_complete (simplex_of_exact hw ht hz hr) _ _

end LightEFTSpanners.StrictLP
