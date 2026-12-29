import Unlayered.Polygon
import Unlayered.Stripes

namespace Unlayered.Pairwise
open Grid SimpleGraph Finset Base InnerGrid Chain
open scoped Classical
noncomputable section

/-- The number of requested directions fixes the scale of the primitive steps. -/
structure Mesh (P : Param) where
  n : ℕ
  pos : 0 < n
  lo : 8*P.J ≤ n^2
  hi : n^2 ≤ 32*P.J

namespace Mesh
variable {P : Param} (M : Mesh P)

def A := 512*P.c*P.J*M.n
def vecO (a : P.Idx) : Vec := vector M.n M.A (P.index a)
def directions := univ.image M.vecO
def level (a b : P.Idx) := height M.n M.A (P.index a) (P.index b)

theorem ap : 0 < M.A := by have := P.jp; have := P.cp; have := M.pos; unfold A; positivity
theorem index_lt (a : P.Idx) : P.index a < (codes M.n).card :=
  (P.index_lt a).trans_le (enough M.lo)
theorem lower_A : 512*((P.J : ℤ)*M.n) ≤ M.A := by
  have h := Nat.le_mul_of_pos_right 512 P.cp
  have h' := Nat.mul_le_mul_right M.n (Nat.mul_le_mul_right P.J h)
  rw [← mul_assoc]
  exact_mod_cast h'

theorem ranges (a : P.Idx) :
    ((M.A : ℤ) - (P.J : ℤ)*M.n ≤ (M.vecO a).1 ∧ (M.vecO a).1 ≤ M.A) ∧
    (0 ≤ (M.vecO a).2 ∧ (M.vecO a).2 ≤ (P.J : ℤ)*M.n) := by
  obtain ⟨hx,hy⟩ := spans (M.index_lt a)
  have hl : (P.index a : ℤ)*M.n ≤ (P.J : ℤ)*M.n := by
    exact_mod_cast Nat.mul_le_mul_right M.n (P.index_lt a).le
  simp only [vecO,vector]
  exact ⟨⟨sub_le_sub_left (hx.2.trans hl) _,sub_le_self _ hx.1⟩,hy.1,hy.2.trans hl⟩

theorem bounds (a : P.Idx) :
    0 < (M.vecO a).1 ∧ (M.A : ℤ) ≤ 2*(M.vecO a).1 ∧ (M.vecO a).1 ≤ M.A ∧
    0 ≤ (M.vecO a).2 ∧ 2*(M.vecO a).2 ≤ (M.vecO a).1 := by
  have := M.ranges a
  have := M.lower_A
  have := M.ap
  omega

theorem extent (a b : P.Idx) :
    D M.n*((M.A : ℤ)-P.J*M.n) ≤ M.level a b ∧
    M.level a b ≤ D M.n*((M.A : ℤ)+8*(P.J : ℤ)*M.n) := by
  obtain ⟨hx,hy⟩ := M.ranges b
  obtain ⟨hs,hs'⟩ := bounded (M.index_lt a)
  have hd : 0 ≤ D M.n := by unfold D; positivity
  change _ ≤ D M.n*(M.vecO b).1 + S M.n (P.index a)*(M.vecO b).2 ∧
    D M.n*(M.vecO b).1 + S M.n (P.index a)*(M.vecO b).2 ≤ _
  constructor
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left hx.1 hd) (mul_nonneg hs hy.1)
  · have he := mul_le_mul hs' hy.2 hy.1 (by positivity)
    linarith only [he,mul_le_mul_of_nonneg_left hx.2 hd]

theorem positive (a b : P.Idx) : 0 < M.level a b := by
  have := M.lower_A
  have := M.ap
  have := M.pos
  exact (mul_pos (by unfold D; positivity : 0 < D M.n)
    (by omega : 0 < (M.A : ℤ)-P.J*M.n)).trans_le (M.extent a b).1

theorem loss (a b : P.Idx) :
    (M.n : ℤ)*((P.index a : ℤ)-P.index b)^2 ≤ 8*(M.level a a-M.level a b) :=
  Chain.loss M.A (M.index_lt a) (M.index_lt b)

theorem eq_index {a b : P.Idx} (h : M.level a b = M.level a a) : a = b := by
  have hh := M.loss a b
  rw [h,sub_self,mul_zero] at hh
  have hp : 0 < (M.n : ℤ) := by exact_mod_cast M.pos
  have hs := nonpos_of_mul_nonpos_right hh hp
  exact P.index_inj (Int.ofNat_inj.mp (sub_eq_zero.mp
    (sq_eq_zero_iff.mp (le_antisymm hs (sq_nonneg _)))))

theorem vec_inj : Function.Injective M.vecO := by
  intro a b h
  apply M.eq_index
  change D M.n*(M.vecO b).1 + S M.n (P.index a)*(M.vecO b).2 =
    D M.n*(M.vecO a).1 + S M.n (P.index a)*(M.vecO a).2
  rw [h]

theorem exposes (a : P.Idx) :
    Exposes M.directions (M.vecO a) (D M.n) (S M.n (P.index a)) := by
  refine ⟨M.positive a a,?_⟩
  intro u hu
  obtain ⟨b,_,rfl⟩ := mem_image.mp hu
  change -M.level a a < M.level a b ∧ M.level a b ≤ M.level a a ∧
    (M.level a b = M.level a a → M.vecO b = M.vecO a)
  exact ⟨by linarith [M.positive a a,M.positive a b],
    by linarith [M.loss a b,mul_nonneg (Int.natCast_nonneg M.n) (sq_nonneg ((P.index a : ℤ)-P.index b))],fun h => congrArg M.vecO (M.eq_index h).symm⟩

def matching : P.Idx ≃ ↥M.directions :=
  Equiv.ofBijective (fun a => ⟨M.vecO a, mem_image.mpr ⟨a,mem_univ _,rfl⟩⟩) (by
    constructor
    · intro a b h
      exact M.vec_inj (congrArg Subtype.val h)
    · rintro ⟨v,hv⟩
      obtain ⟨a,_,rfl⟩ := mem_image.mp hv
      exact ⟨a,rfl⟩)

theorem direction_count : M.directions.card = P.β*P.c := by
  rw [directions,card_image_of_injective _ M.vec_inj,card_univ,P.population]

theorem conditions {n : ℕ} (hn : 4*M.A ≤ n) :
    Conditions n n M.A M.directions := by
  refine ⟨by exact_mod_cast hn,?_,Unlayered.Base.strong_of_exposed ?_⟩
  · intro u hu
    obtain ⟨a,_,rfl⟩ := mem_image.mp hu
    obtain ⟨_,h₁,h₂,h₃,h₄⟩ := M.bounds a
    exact ⟨h₁,h₂,h₃,by linarith only [mul_le_mul_of_nonneg_left h₄ (Int.natCast_nonneg n)]⟩
  · intro u hu
    obtain ⟨a,_,rfl⟩ := mem_image.mp hu
    exact ⟨_,_,M.exposes a⟩

def config {n : ℕ} (hn : 4*M.A ≤ n) : Product.Config :=
  ⟨n,n,M.A,M.directions,P.w,P.h,P.r,W P.c,M.conditions hn,P.hi,M.matching.symm,P.m⟩

end Mesh
end
end Unlayered.Pairwise
