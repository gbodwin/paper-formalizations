import Better.RealSpanners
import Better.Lower
namespace Better

theorem third {x : ℝ} (h : 0 ≤ x) : (x^(1/3 : ℝ))^3 = x := by
  rw [← Real.rpow_mul_natCast h]
  norm_num

theorem two_thirds {x : ℝ} (h : 0 ≤ x) : (x^(2/3 : ℝ))^3 = x^2 := by
  rw [← Real.rpow_mul_natCast h]
  norm_num

theorem upper_rate {n p m : ℕ} (cnt : m^3 ≤ 36^3*(n^2*p^2+n^3*p)) :
    (m : ℝ) ≤ 36*((n:ℝ)^(2/3:ℝ)*(p:ℝ)^(2/3:ℝ)+(n:ℝ)*(p:ℝ)^(1/3:ℝ)) := by
  have t : (m : ℝ)^3 ≤ 36^3*((n : ℝ)^2*(p:ℝ)^2+(n:ℝ)^3*p) := by exact_mod_cast cnt
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
  apply t.trans
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  let x := (n:ℝ)^(2/3:ℝ)*(p:ℝ)^(2/3:ℝ)
  let y := (n:ℝ)*(p:ℝ)^(1/3:ℝ)
  have h : x^3+y^3 ≤ (x+y)^3 := by
    nlinarith only [show 0 ≤ x^2*y by unfold x y; positivity,
      show 0 ≤ x*y^2 by unfold x y; positivity]
  unfold x y at h
  rwa [mul_pow,mul_pow,two_thirds (by positivity),two_thirds (by positivity),third (by positivity)] at h

theorem upper_real {V : Type*} [Fintype V] (G : SimpleGraph V) (P : Finset (V × V)) :
    ∃ H : SimpleGraph V, H ≤ G ∧ (∀ q ∈ P, H.edist q.1 q.2 = G.edist q.1 q.2) ∧
      (H.edgeSet.ncard : ℝ) ≤ 36*((Fintype.card V:ℝ)^(2/3:ℝ)*(P.card:ℝ)^(2/3:ℝ) +
        (Fintype.card V:ℝ)*(P.card:ℝ)^(1/3:ℝ)) := by
  obtain ⟨H,le,dist,c⟩ := theorem_two G P
  exact ⟨H,le,dist,upper_rate c⟩

theorem lower_rate {n p m : ℕ} (c : min (n^2+n*p^2) (n^2*p) ≤ 128*m^2) :
    min ((n:ℝ)+Real.sqrt n*p) ((n:ℝ)*Real.sqrt p) ≤ 16*m := by
  rcases min_le_iff.mp c with first|second
  · apply min_le_of_left_le
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
    have h : (n:ℝ)^2+(n:ℝ)*(p:ℝ)^2 ≤ 128*(m:ℝ)^2 := by exact_mod_cast first
    have r := sq_nonneg ((n:ℝ)-Real.sqrt n*p)
    have hx : (Real.sqrt n*(p:ℝ))^2 = (n:ℝ)*(p:ℝ)^2 := by
      rw [mul_pow,Real.sq_sqrt (by positivity)]
    nlinarith only [r,hx,h]
  · apply min_le_of_right_le
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
    have h : (n:ℝ)^2*p ≤ 128*(m:ℝ)^2 := by exact_mod_cast second
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    nlinarith

theorem lower_real (N : ℕ) :
    ∃ n > N, ∀ p ≤ n^2,
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (P : Finset (V × V))
        (π : Scheme G) (H : SimpleGraph V),
        Fintype.card V = n ∧ P.card = p ∧ Consistent π ∧
        H.edgeSet = overlay π P ∧ H ≤ G ∧
        (∀ a ∈ P, H.edist a.1 a.2 = G.edist a.1 a.2) ∧
        min ((n:ℝ)+Real.sqrt n*p) ((n:ℝ)*Real.sqrt p) ≤ 16*H.edgeSet.ncard := by
  obtain ⟨n,hn,ex⟩ := theorem_one N
  refine ⟨n,hn,?_⟩
  intro p hp
  obtain ⟨V,inst,G,P,π,H,nv,pv,con,eq,sub,pres,bd⟩ := ex p hp
  exact ⟨V,inst,G,P,π,H,nv,pv,con,eq,sub,pres,lower_rate bd⟩

namespace Balls
universe u

/-- The uniform finite reading of Conjectures 3 and 11 in the original
real powers. -/
def PreserverConjecture : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (P : Finset (V × V)),
    ∃ H : SimpleGraph V, H ≤ G ∧ (∀ q ∈ P, H.edist q.1 q.2 = G.edist q.1 q.2) ∧
      (H.edgeSet.ncard : ℝ) ≤ C*((Fintype.card V:ℝ)^(2/3:ℝ)*(P.card:ℝ)^(2/3:ℝ)+Fintype.card V)

theorem conjecture_cubes (h : PreserverConjecture.{u}) : ∃ K, Conjecture.{u} K := by
  obtain ⟨C,hc,bound⟩ := h
  refine ⟨2*⌈C⌉₊,?_⟩
  intro V inst G P
  obtain ⟨H,sub,dist,size⟩ := bound G P
  refine ⟨H,sub,dist,?_⟩
  let x := (Fintype.card V:ℝ)^(2/3:ℝ)*(P.card:ℝ)^(2/3:ℝ)
  let n := (Fintype.card V:ℝ)
  have hx : 0 ≤ x := by unfold x; positivity
  have hn : 0 ≤ n := by unfold n; positivity
  have up : (H.edgeSet.ncard : ℝ) ≤ (2*⌈C⌉₊:ℝ)*max x n := by
    apply size.trans
    rw [mul_assoc,mul_left_comm (2:ℝ)]
    exact mul_le_mul (Nat.le_ceil _) (by linarith [le_max_left x n,le_max_right x n] :
      x+n ≤ 2*max x n) (by positivity) (by positivity)
  have cube : (max x n)^3 ≤ n^3+(Fintype.card V:ℝ)^2*(P.card:ℝ)^2 := by
    have e : x^3 = (Fintype.card V:ℝ)^2*(P.card:ℝ)^2 := by
      unfold x
      rw [mul_pow,two_thirds (by positivity),two_thirds (by positivity)]
    rw [← e]
    rcases le_total x n with l|l
    · rw [max_eq_right l]; exact le_add_of_nonneg_right (by positivity)
    rw [max_eq_left l]; exact le_add_of_nonneg_left (by positivity)
  have bd := pow_le_pow_left₀ (by positivity) up 3
  rw [mul_pow] at bd
  have fin := bd.trans (mul_le_mul_of_nonneg_left cube (by positivity))
  unfold n at fin
  exact_mod_cast fin

theorem conditional_real (c : PreserverConjecture.{u}) {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ RealGuarantee.{u} ε C (fun _ _ => True) := by
  obtain ⟨_,h⟩ := conjecture_cubes c
  exact theorem_four h pos
end Balls
end Better
