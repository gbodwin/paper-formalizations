import Mean21
noncomputable section
open scoped Classical
open Finset
namespace Greedy
variable {V I : Type} [Fintype V] [Fintype I]

theorem Sign.mul {x y : ℝ} (hx : Sign x) (hy : Sign y) : Sign (x*y) := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> norm_num [Sign]
theorem Sign.sq {x : ℝ} (hx : Sign x) : x*x=1 := by rcases hx with rfl|rfl <;> norm_num

structure System (I : Type) [Fintype I] where
  f : I → I → ℝ
  bit : ∀ i j, Sign (f i j)
  orth : ∀ i j, ∑ x, f i x * f j x = if i=j then (Fintype.card I:ℝ) else 0

def tensor (u v : I → I → ℝ) (x y : I) := ∑ i, u i x * v i y
def kr (u : I → I → ℝ) (v : V → V → ℝ) (i j : I × V) := u i.1 j.1 * v i.2 j.2
omit [Fintype I] [Fintype V] in
theorem flipkr (u : I → I → ℝ) (v : V → V → ℝ) (i j : I × V) :
    kr u v i j = u i.1 j.1 * v i.2 j.2 := rfl

theorem product_sum (a : I → ℝ) (b : V → ℝ) :
    ∑ p : I × V, a p.1 * b p.2 = (∑ i, a i) * ∑ j, b j := by
  rw [Fintype.sum_prod_type,sum_mul]
  simp_rw [mul_sum]

def prodSys (u : System I) (v : System V) : System (I × V) where
  f := kr u.f v.f
  bit := fun i j => (u.bit _ _).mul (v.bit _ _)
  orth := by
    intro i j
    refine Eq.trans (b:=(∑ x,u.f i.1 x*u.f j.1 x)*(∑ y,v.f i.2 y*v.f j.2 y)) ?_ ?_
    · rw [← product_sum]
      apply sum_congr rfl
      intro x _
      unfold kr
      ring
    rw [u.orth,v.orth,Fintype.card_prod,Nat.cast_mul]
    by_cases h : i.1=j.1 <;> by_cases g : i.2=j.2 <;> simp [Prod.ext_iff,h,g]

def two : System Bool where
  f := fun i x => if i && x then -1 else 1
  bit := by intro i j; split <;> simp [Sign]
  orth := by intro i j; cases i <;> cases j <;> norm_num [Fintype.sum_bool]
abbrev Q := Bool × Bool
abbrev T := Q × Bool
def four := prodSys two two
def eight := prodSys four two
def z4 : Q := (false,false)
def z8 : T := (z4,false)
def rev {J : Type} (z i : J) : ℝ := if i=z then -1 else 1

def switch (u : System I) (r : I → ℝ) (h : ∀ i, Sign (r i)) : System I where
  f := fun i x => r i * u.f i x
  bit := fun i j => (h i).mul (u.bit _ _)
  orth := by
    intro i j
    have e (x) : r i * u.f i x * (r j * u.f j x) = r i*r j * (u.f i x * u.f j x) := by ring
    simp_rw [e,← mul_sum,u.orth]
    split
    next a => subst j; rw [(h i).sq,one_mul]
    next => ring

structure Block (I : Type) [Fintype I] (d : ℝ) where
  L : System I
  R : System I
  H : I → I → ℝ
  bit : ∀ x y, Sign (H x y)
  sym : ∀ x y, H x y = H y x
  diag : ∀ x, H x x = 1
  val : ∀ x y, tensor L.f R.f x y = d*H x y

theorem weighted_sum (u : System I) (z : I) (a b : ℝ) (x y : I)
    (hz : ∀ j, u.f z j = 1) (hs : ∀ i j, u.f i j = u.f j i) :
    ∑ i, (if i=z then a else b) * u.f i x * u.f i y =
      (a-b) + b*(if x=y then (Fintype.card I:ℝ) else 0) := by
  have e (i) : (if i=z then a else b) * u.f i x * u.f i y =
      (if i=z then a-b else 0) + b*(u.f x i * u.f y i) := by
    rw [← hs i x,← hs i y]
    split
    next h => subst i; rw [hz,hz]; ring
    next => ring
  simp_rw [e,sum_add_distrib,← mul_sum,u.orth]
  simp

def base : Block Q 2 where
  L := four
  R := switch four (rev z4) (by intro i; unfold rev; split <;> simp [Sign])
  H := fun x y => if x=y then 1 else -1
  bit := by intro i j; split <;> simp [Sign]
  sym := by intro x y; simp [eq_comm]
  diag := by simp
  val := by
    intro x y
    have hz (j) : four.f z4 j = 1 := by simp [four,prodSys,kr,two,z4]
    have hs (i j) : four.f i j = four.f j i := by simp [four,prodSys,kr,two,and_comm]
    have e := weighted_sum four z4 (-1) 1 x y hz hs
    unfold tensor
    simp only [switch,rev]
    refine Eq.trans ?_ (e.trans ?_)
    · apply sum_congr rfl
      intro i _
      by_cases h : i=z4 <;> simp [h]
    · by_cases h : x=y <;> norm_num [h,Fintype.card_prod]

def extend {d : ℝ} (B : Block I d) : Block (I × Q) (d*2) where
  L := prodSys B.L base.L
  R := prodSys B.R base.R
  H := kr B.H base.H
  bit := fun _ _ => (B.bit _ _).mul (base.bit _ _)
  sym := by intro x y; unfold kr; rw [B.sym,base.sym]
  diag := by intro x; simp [kr,B.diag,base.diag]
  val := by
    intro x y
    refine Eq.trans (b:=tensor B.L.f B.R.f x.1 y.1 * tensor base.L.f base.R.f x.2 y.2) ?_ ?_
    · unfold tensor
      rw [← product_sum]
      apply sum_congr rfl
      intro i _
      simp only [prodSys,kr]
      ring
    rw [B.val,base.val]
    unfold kr
    ring
theorem blocks (k : ℕ) : ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J),
    Fintype.card J = 4^(k+1) ∧ Nonempty (Block J (2^(k+1))) := by
  induction k with
  | zero => exact ⟨Q,inferInstance,inferInstance,by simp [Q,Fintype.card_prod],by simpa using (show Nonempty (Block Q 2) from ⟨base⟩)⟩
  | succ k ih =>
    obtain ⟨J,h,g,t,⟨b⟩⟩ := ih
    refine ⟨J × Q,inferInstance,inferInstance,?_,?_⟩
    · rw [Fintype.card_prod,t,pow_succ _ (k+1)]
      simp [Q,Fintype.card_prod]
    · rw [pow_succ _ (k+1)]
      exact ⟨extend b⟩
end Greedy
