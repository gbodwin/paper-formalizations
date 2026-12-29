import ReachabilityPreservers.UniqueRows

namespace ReachabilityPreservers.Short
open Finset
variable {I J : Type*} [Fintype I] [Fintype J]

def dot (a : I → ℤ) (p : I → ℕ) : ℤ := ∑ i, a i * p i
def rounded (p : I → ℕ) (M k : ℕ) (i : I) := k*p i / M
def rem (p : I → ℕ) (M k : ℕ) (i : I) := k*p i % M

theorem residual {a : I → ℤ} {p : I → ℕ} (e : dot a p = 0) (k M : ℕ) :
    dot a (rem p M k) + (M:ℤ) * dot a (rounded p M k) = 0 := by
  rw [← mul_zero (k:ℤ),← e]
  simp only [dot,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have h : (rem p M k i:ℤ) + M * (rounded p M k i:ℤ) = (k:ℤ)*p i := by
    exact_mod_cast Nat.mod_add_div (k*p i) M
  rw [show (↑k:ℤ)*(a i*↑(p i)) = a i*(↑k*↑(p i)) by ring,← h]; ring

theorem range_bound {a : I → ℤ} {p : I → ℕ} {B M : ℕ} (e : dot a p = 0)
    (h : ∀ i, (a i).natAbs ≤ B) (m : 0 < M) (k : ℕ) :
    (dot a (rounded p M k)).natAbs ≤ Fintype.card I * B := by
  have u := residual e k M
  have g : M * (dot a (rounded p M k)).natAbs = (dot a (rem p M k)).natAbs := by
    have r : (M:ℤ)*dot a (rounded p M k) = -dot a (rem p M k) := by omega
    simpa [Int.natAbs_mul] using congrArg Int.natAbs r
  apply Nat.le_of_mul_le_mul_left _ m
  rw [g]
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : I, B*M := sum_le_sum fun i _ => by
      rw [Int.natAbs_mul,Int.natAbs_natCast]
      exact Nat.mul_le_mul (h i) (Nat.mod_lt _ m).le
    _ = _ := by simp [mul_comm,mul_left_comm]

omit [Fintype I] [Fintype J] in
theorem collide {R : Type*} [Fintype R] {B : ℕ} (f : ℕ → R → ℤ)
    (h : ∀ k j, (f k j).natAbs ≤ B) :
    ∃ k l : ℕ, k < l ∧ l ≤ (2*B+1)^Fintype.card R ∧ f k = f l := by
  classical
  let D := (2*B+1)^Fintype.card R
  let g : Fin (D+1) → R → Fin (2*B+1) := fun k j =>
    ⟨(f k j + (B:ℤ)).toNat,by have := h k j;omega⟩
  have bad : ¬ Function.Injective g := by
    intro inj
    have w := Fintype.card_le_of_injective g inj
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at w
    exact Nat.not_succ_le_self D w
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨k,l,e,n⟩ := bad
  have same : f k = f l := by
    funext j
    have q : (f k j + (B:ℤ)).toNat = (f l j + (B:ℤ)).toNat :=
      congrArg Fin.val (congrFun e j)
    have := h k j
    have := h l j
    omega
  rcases lt_or_gt_of_ne n with b|b
  · exact ⟨k,l,b,Nat.le_of_lt_succ l.isLt,same⟩
  · exact ⟨l,k,b,Nat.le_of_lt_succ k.isLt,same.symm⟩

theorem dot_sub (a : I → ℤ) (x y : I → ℕ) (h : ∀ i, y i ≤ x i) :
    dot a (fun i => x i-y i) = dot a x-dot a y := by
  simp [dot,Nat.cast_sub (h _),mul_sub,sum_sub_distrib]

def Sol (A : J → I → ℤ) (d : I) (p : I → ℕ) := 0 < p d ∧ ∀ j, dot (A j) p = 0

def bound (n m B : ℕ) := (2*(n*B)+1)^m

theorem small {A : J → I → ℤ} {d : I} {B : ℕ}
    (h : ∀ j i, (A j i).natAbs ≤ B) (yes : ∃ p, Sol A d p) :
    ∃ p, Sol A d p ∧ ∀ i, p i ≤ bound (Fintype.card I) (Fintype.card J) B := by
  classical
  have z : ∃ n, ∃ p, Sol A d p ∧ ∑ i, p i = n := by
    obtain ⟨p,u⟩ := yes
    exact ⟨_,p,u,rfl⟩
  obtain ⟨p,u,e⟩ := Nat.find_spec z
  have least (y) (g : Sol A d y) : ∑ i, p i ≤ ∑ i, y i :=
    e.le.trans (Nat.find_min' z ⟨y,g,rfl⟩)
  obtain ⟨r,_,w⟩ := exists_max_image univ p ⟨d,mem_univ _⟩
  have m : 0 < p r := u.1.trans_le (w d (mem_univ _))
  refine ⟨p,u,fun i => (w i (mem_univ _)).trans ?_⟩
  by_contra! b
  let v := rounded p (p r)
  obtain ⟨k,l,kl,lm,eq⟩ := collide (fun t j => dot (A j) (v t))
    (fun t j => range_bound (u.2 j) (h j) m t)
  have lt := lt_of_le_of_lt lm b
  have le (i) : v k i ≤ v l i := Nat.div_le_div_right (Nat.mul_le_mul_right _ kl.le)
  have hi (i) : v l i ≤ p i := by
    unfold v rounded
    rw [mul_comm l]
    exact (Nat.div_le_div_right (Nat.mul_le_mul_left _ lt.le)).trans (Nat.mul_div_cancel _ m).le
  let y := fun i => v l i - v k i
  have yr : y r = l-k := by simp [y,v,rounded,Nat.mul_div_cancel _ m]
  have yp (i) : y i ≤ p i := (Nat.sub_le _ _).trans (hi i)
  have ker (j) : dot (A j) y = 0 := by
    rw [show y = _ from rfl,dot_sub _ _ _ le]
    exact sub_eq_zero.mpr (congrFun eq.symm j)
  by_cases pos : 0 < y d
  · exact (not_lt.mpr (least y ⟨pos,ker⟩)) (sum_lt_sum (fun i _ => yp i)
      ⟨r,mem_univ _,by omega⟩)
  let a := fun i => p i-y i
  have f : Sol A d a := by
    refine ⟨by have := u.1; unfold a;omega,fun j => ?_⟩
    unfold a
    rw [dot_sub _ _ _ yp,u.2,ker,sub_zero]
  exact (not_lt.mpr (least a f)) (sum_lt_sum (fun i _ => Nat.sub_le _ _)
    ⟨r,mem_univ _,by unfold a;omega⟩)
end ReachabilityPreservers.Short
