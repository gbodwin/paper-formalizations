import GraphRegularity.Gate

noncomputable section
open Finset
open scoped Classical
namespace GraphRegularity.Cube

abbrev V (k : ℕ) := Fin k → Bool
abbrev Idx (k : ℕ) := Fin k × Fin k
def N (k : ℕ) : ℝ := Fintype.card (V k)
theorem npos (k : ℕ) : 0 < N k := by unfold N; exact_mod_cast Fintype.card_pos

variable {k : ℕ}

def sgn (v : Bool) : ℝ := if v then 1 else -1
def bit (i : Fin k) (x : V k) := sgn (x i)
theorem bit_sq (i : Fin k) (x : V k) : bit i x ^ 2 = 1 := by
  unfold bit sgn
  split <;> norm_num

def flipAt (i : Fin k) : Equiv.Perm (V k) where
  toFun x j := if j = i then !(x j) else x j
  invFun x j := if j = i then !(x j) else x j
  left_inv x := by funext j; by_cases h : j = i <;> simp [h]
  right_inv x := by funext j; by_cases h : j = i <;> simp [h]

theorem neg_bit (i : Fin k) (x : V k) : bit i (flipAt i x) = -bit i x := by
  simp [bit,flipAt,sgn]
  cases x i <;> norm_num

theorem other_bit (i j : Fin k) (h : j ≠ i) (x : V k) :
    bit j (flipAt i x) = bit j x := by simp [bit,flipAt,h]

def Fourth (f : V k → ℝ) (B : ℝ) := (∑ x, (f x)^4) ≤ N k * B^2

theorem extend {f g : V k → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : Fourth f a) (hg : Fourth g b) (i : Fin k)
    (ef : ∀ x, f (flipAt i x) = f x) (eg : ∀ x, g (flipAt i x) = g x) :
    Fourth (fun x => f x + bit i x * g x) (a + 3*b) := by
  unfold Fourth at *
  have hn := npos k
  have cs : ∑ x, (f x)^2 * (g x)^2 ≤ N k * a * b := by
    apply le_of_sq_le_sq _ (by positivity)
    have h := sum_mul_sq_le_sq_mul_sq univ (fun x => (f x)^2) (fun x => (g x)^2)
    simp only [← pow_mul] at h
    refine h.trans ?_
    convert mul_le_mul hf hg (sum_nonneg fun _ _ => by positivity) (by positivity) using 1
    ring
  have e := Equiv.sum_comp (flipAt i) (fun x => (f x + bit i x * g x)^4)
  simp only [ef,eg,neg_bit,neg_mul,← sub_eq_add_neg] at e
  have p (x : V k) :
      (f x + bit i x * g x)^4 + (f x - bit i x * g x)^4 =
      2*(f x)^4 + 12*((f x)^2 * (g x)^2) + 2*(g x)^4 := by
    unfold bit sgn
    split <;> ring
  have h := sum_congr (s₁ := univ) rfl (fun x _ => p x)
  simp only [sum_add_distrib,← mul_sum,e] at h
  linarith only [h,cs,hf,hg,mul_nonneg hn.le (sq_nonneg b)]

def lin (S : Finset (Fin k)) (a : Fin k → ℝ) (x : V k) := ∑ j ∈ S, a j * bit j x

theorem lin_fourth (S : Finset (Fin k)) (a : Fin k → ℝ) :
    Fourth (lin S a) (3*∑ j ∈ S, a j ^ 2) := by
  induction S using Finset.induction_on with
  | empty => simp [Fourth,lin]
  | @insert i S hi ih =>
    have e : lin (insert i S) a = fun x => lin S a x + bit i x * a i := by
      funext x
      rw [lin,sum_insert hi,lin]
      ring
    have h : Fourth (fun _ : V k => a i) (a i ^ 2) := by
      simp [Fourth, N, ← pow_mul]
    rw [e,sum_insert hi,show 3 * (a i ^ 2 + ∑ j ∈ S, a j ^ 2) =
      3*(∑ j ∈ S, a j ^ 2) + 3*a i ^ 2 by ring]
    apply extend (by positivity) (by positivity) ih h i _ (fun _ => rfl)
    intro x
    exact sum_congr rfl fun j hj => by rw [other_bit i j (ne_of_mem_of_not_mem hj hi)]

def pair (i : Idx k) (x : V k) := if i.1 = i.2 then (0:ℝ) else bit i.1 x * bit i.2 x
def quad (S : Finset (Fin k)) (b : Idx k → ℝ) (x : V k) :=
  ∑ i ∈ S, ∑ j ∈ S, b (i,j) * pair (i,j) x
def size (S : Finset (Fin k)) (b : Idx k → ℝ) :=
  ∑ i ∈ S, ∑ j ∈ S, (b (i,j))^2

theorem quad_fourth (S : Finset (Fin k)) (b : Idx k → ℝ) :
    Fourth (quad S b) (18 * size S b) := by
  induction S using Finset.induction_on with
  | empty => simp [Fourth,quad,size]
  | @insert i S hi ih =>
    let a (j : Fin k) := b (i,j) + b (j,i)
    have eq : quad (insert i S) b = fun x => quad S b x + bit i x * lin S a x := by
      funext x
      simp only [quad, sum_insert hi, sum_add_distrib,lin,mul_sum]
      rw [show pair (i,i) x = 0 by simp [pair],mul_zero,zero_add,← add_assoc,add_comm (_ + _)]
      congr 1
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro j hj
      have ne := ne_of_mem_of_not_mem hj hi
      simp [pair, ne, Ne.symm ne, a]
      ring
    have hs : 18*size S b + 3*(3*∑ j ∈ S, (a j)^2) ≤ 18*size (insert i S) b := by
      have h : ∑ j ∈ S, (a j)^2 ≤ ∑ j ∈ S, (2*b (i,j)^2 + 2*b (j,i)^2) := by
        apply sum_le_sum
        intro j _
        unfold a
        nlinarith [sq_nonneg (b (i,j) - b (j,i))]
      simp only [sum_add_distrib,← mul_sum] at h
      simp only [size,sum_insert hi,sum_add_distrib]
      linarith only [h,sq_nonneg (b (i,i))]
    have hf (x : V k) : quad S b (flipAt i x) = quad S b x := by
      apply sum_congr rfl
      intro j hj
      apply sum_congr rfl
      intro l hl
      simp only [pair,other_bit i j (ne_of_mem_of_not_mem hj hi),
        other_bit i l (ne_of_mem_of_not_mem hl hi)]
    have hg (x : V k) : lin S a (flipAt i x) = lin S a x :=
      sum_congr rfl fun j hj => by rw [other_bit i j (ne_of_mem_of_not_mem hj hi)]
    rw [eq]
    have hp : 0 ≤ 18 * size S b := by unfold size; positivity
    exact (extend hp (by positivity) ih (lin_fourth S a) i hf hg).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs 2) (npos k).le)

def test (b : Vec (Idx k)) (x : V k) := ∑ i, b i * pair i x

theorem fourth (b : Vec (Idx k)) (hb : ‖b‖ = 1) :
    ∑ x, test b x ^ 4 ≤ 324 * N k := by
  have e : size univ b = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq b
    rw [hb,one_pow,Fintype.sum_prod_type] at h
    exact h.symm
  have h := quad_fourth univ b
  rw [Fourth,e] at h
  simp only [test,Fintype.sum_prod_type]
  unfold quad at h
  linarith only [h]

end GraphRegularity.Cube
