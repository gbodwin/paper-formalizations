import Unlayered.Scales
namespace Unlayered.Pairwise.Param
open Grid SimpleGraph Finset Base InnerGrid
open scoped Classical
noncomputable section
variable (P : Param)

def row : Source P.w P.h P.r ≃ Fin P.β :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_congr (sourceEquiv (h := P.h) P.hi.wide),Fintype.card_prod,
      Fintype.card_fin,Fintype.card_fin]; rfl)
def stripe : ↥(W P.c) ≃ Fin P.c := (W P.c).equivFinOfCardEq (InnerGrid.card _)

def index (a : P.Idx) : ℕ := 2*P.β * (P.stripe a.2).val + (P.row a.1).val

theorem index_lt (a : P.Idx) : P.index a < P.J := by
  have hh := Nat.mul_le_mul_left (2*P.β) (show (P.stripe a.2).val+1 ≤ P.c from
    (P.stripe a.2).isLt)
  rw [mul_add,mul_one,mul_right_comm 2 P.β P.c] at hh
  unfold index J
  have := (P.row a.1).isLt
  omega

theorem spacing {a b : P.Idx} (h : (P.stripe a.2).val < (P.stripe b.2).val) :
    P.index a + P.β ≤ P.index b := by
  have hh := Nat.mul_le_mul_left (2*P.β)
    (show (P.stripe a.2).val+1 ≤ (P.stripe b.2).val from h)
  rw [mul_add,mul_one] at hh
  unfold index
  have := (P.row a.1).isLt
  omega

theorem separate {a b : P.Idx} (h : a.2 ≠ b.2) :
    P.index a + P.β ≤ P.index b ∨ P.index b + P.β ≤ P.index a := by
  rcases lt_trichotomy (P.stripe a.2).val (P.stripe b.2).val with h'|h'|h'
  · exact .inl (P.spacing h')
  · exact (h (P.stripe.injective (Fin.ext h'))).elim
  · exact .inr (P.spacing h')

theorem index_inj : Function.Injective P.index := by
  intro a b h
  have he : a.2 = b.2 := by
    by_contra hn
    have := P.separate hn
    have := P.bp
    omega
  unfold index at h
  rw [he] at h
  exact Prod.ext (P.row.injective (Fin.ext (Nat.add_left_cancel h))) he

def vecO (a : P.Idx) : Vec := ((P.A : ℤ) - (P.index a : ℤ)^2, P.index a)
def directions := univ.image P.vecO

theorem vec_inj : Function.Injective P.vecO := by
  intro a b h
  exact P.index_inj (Int.ofNat_inj.mp (congrArg Prod.snd h))

def matching : P.Idx ≃ ↥P.directions :=
  Equiv.ofBijective (fun a => ⟨P.vecO a, mem_image.mpr ⟨a,mem_univ _,rfl⟩⟩) (by
    constructor
    · intro a b h
      exact P.vec_inj (congrArg Subtype.val h)
    · rintro ⟨v,hv⟩
      obtain ⟨a,_,rfl⟩ := mem_image.mp hv
      exact ⟨a,rfl⟩)

theorem direction_count : P.directions.card = P.β*P.c := by
  rw [directions,card_image_of_injective _ P.vec_inj,card_univ,P.population]

theorem bounds (a : P.Idx) :
    0 < (P.vecO a).1 ∧ (P.A : ℤ) ≤ 2*(P.vecO a).1 ∧ (P.vecO a).1 ≤ P.A ∧
    0 ≤ (P.vecO a).2 ∧ 2*(P.vecO a).2 ≤ (P.vecO a).1 := by
  have ha : (P.A : ℤ) = 16*(P.c : ℤ)*P.J^2 := by simp [A]
  have hc : 1 ≤ (P.c : ℤ) := by have := P.cp; omega
  have hj : (P.index a : ℤ) < P.J := by exact_mod_cast P.index_lt a
  have hs : (P.index a : ℤ)^2 ≤ (P.J : ℤ)^2 :=
    pow_le_pow_left₀ (by positivity) hj.le 2
  have hb : 16*(P.J : ℤ)^2 ≤ P.A := by
    rw [ha,mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hc) (by decide)
  have hp : (P.J : ℤ) ≤ (P.J : ℤ)^2 := by nlinarith [P.jp]
  simp only [vecO]
  have hn : 0 ≤ (P.index a : ℤ) := by positivity
  exact ⟨by linarith,by linarith,by linarith [sq_nonneg (P.index a : ℤ)],hn,by linarith⟩

theorem exposes (a : P.Idx) :
    Exposes P.directions (P.vecO a) 1 (2*(P.index a : ℤ)) := by
  have pos (b : P.Idx) : 0 < 1*(P.vecO b).1 + 2*(P.index a : ℤ)*(P.vecO b).2 :=
    add_pos_of_pos_of_nonneg (by simpa using (P.bounds b).1)
      (mul_nonneg (by positivity) (P.bounds b).2.2.2.1)
  refine ⟨pos a,?_⟩
  intro u hu
  obtain ⟨b,_,rfl⟩ := mem_image.mp hu
  refine ⟨by linarith [pos a,pos b],?_,?_⟩
  · simp only [vecO]
    linarith only [sq_nonneg ((P.index b : ℤ)-P.index a)]
  · intro he
    simp only [vecO] at he
    have he' : ((P.index b : ℤ)-P.index a)^2 = 0 := by linarith only [he]
    have eq := P.index_inj (Int.ofNat_inj.mp (sub_eq_zero.mp (sq_eq_zero_iff.mp he')))
    rw [eq]

theorem conditions {n : ℕ} (hn : 4*P.A ≤ n) :
    Conditions n n P.A P.directions := by
  refine ⟨by exact_mod_cast hn,?_,Unlayered.Base.strong_of_exposed ?_⟩
  · intro u hu
    obtain ⟨a,_,rfl⟩ := mem_image.mp hu
    obtain ⟨_,h₁,h₂,h₃,h₄⟩ := P.bounds a
    exact ⟨h₁,h₂,h₃,by linarith only [mul_le_mul_of_nonneg_left h₄ (Int.natCast_nonneg n)]⟩
  · intro u hu
    obtain ⟨a,_,rfl⟩ := mem_image.mp hu
    exact ⟨_,_,P.exposes a⟩

def config {n : ℕ} (hn : 4*P.A ≤ n) : Product.Config :=
  ⟨n,n,P.A,P.directions,P.w,P.h,P.r,W P.c,P.conditions hn,P.hi,P.matching.symm,P.m⟩

end
end Unlayered.Pairwise.Param
