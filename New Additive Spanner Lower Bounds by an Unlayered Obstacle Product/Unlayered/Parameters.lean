import Unlayered.Forcing

/-! A two-scale sufficiency theorem for both lower bounds. With outer
radius c^195 t^3 and outer side proportional to radius times k, the
target gap is t^2 for k ≥ t^2. Numerical constants and the fixed rescaling
of the edge budget can be absorbed in the coefficient A. -/
namespace Unlayered
open Forcing Finset

/-- The explicit product-construction obligation, still open.
We require only arbitrarily large admissible t at each edge budget c. -/
def Products : Prop :=
  ∃ A C : ℕ, 1 ≤ A ∧ 1 ≤ C ∧ ∀ c ≥ C, ∀ T : ℕ, ∃ t ≥ T, ∀ k ≥ t^2,
    ∃ (n : ℕ) (G : Graph n) (P : Finset (Fin n × Fin n)) (F : Family G P (t^2)),
      2*(c*n) < (∑ p ∈ P.attach, (F.route p.val p.property).blocks.card) ∧
      k^2 ≤ n ∧ n ≤ A*c^534*t^10*k^2 ∧
      k ≤ P.card ∧ P.card ≤ A*c^515*t^8*k

private theorem le_square (k : ℕ) : k ≤ k^2 := by
  rw [pow_two]
  exact Nat.le_mul_self _

set_option exponentiation.threshold 600 in
theorem five_of_products (hp : Products) : Theorem5 := by
  obtain ⟨A,C,hA,hC,h⟩ := hp
  refine ⟨A,C,?_⟩
  intro c hc N
  obtain ⟨t,ht,hk⟩ := h c hc N
  obtain ⟨n,G,P,F,hmass,hn,hn',_⟩ := hk (t^2) le_rfl
  have hl : N ≤ n := ht.trans ((le_square _).trans ((le_square _).trans hn))
  refine ⟨n,hl,G,t^2,hn'.trans ?_,?_⟩
  · have h₁ : A ≤ A^7 := by
      simpa using Nat.pow_le_pow_right hA (by decide : 1 ≤ 7)
    have h₂ : c^534 ≤ c^560 := Nat.pow_le_pow_right (hC.trans hc) (by decide)
    calc
      _ ≤ A^7*c^560*t^10*(t^2)^2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul h₁ h₂))
      _ = _ := by ring
  · intro H hs hb
    obtain ⟨p,_,hr,hg⟩ := forcing F c hmass H hs hb
    exact ⟨p,mem_univ _,hr,hg⟩

theorem six_of_products (hp : Products) : Theorem6 := by
  obtain ⟨A,C,_,_,h⟩ := hp
  refine ⟨C,?_⟩
  intro c hc
  obtain ⟨t,ht,hk⟩ := h c hc c
  let B := A*c^534*t^10
  let D := A*c^515*t^8
  refine ⟨max B (D^2),?_⟩
  intro N
  let k := max N (t^2)
  obtain ⟨n,G,P,F,hmass,hn,hn',hP,hP'⟩ := hk k (le_max_right ..)
  refine ⟨n,(le_max_left N (t^2)).trans ((le_square k).trans hn),G,P,?_,?_,?_⟩
  · exact hn'.trans (Nat.mul_le_mul (le_max_left ..) (Nat.pow_le_pow_left hP _))
  · have he : P.card^2 ≤ (D*k)^2 := Nat.pow_le_pow_left hP' 2
    rw [mul_pow] at he
    exact he.trans (Nat.mul_le_mul (le_max_right ..) hn)
  · intro H hs hb
    obtain ⟨p,hp,hr,hg⟩ := forcing F c hmass H hs hb
    exact ⟨p,hp,hr,(add_le_add_right
      (ENat.natCast_le_natCast.mpr (ht.trans (le_square _))) _).trans hg⟩

theorem main_of_products (hp : Products) : Theorem2 ∧ Theorem4 :=
  ⟨two_of_five (five_of_products hp),four_of_six (six_of_products hp)⟩

end Unlayered
