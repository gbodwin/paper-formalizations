import Better.StripScale
namespace Better.Balls.Strip
open Finset
variable {u j b D : ℕ}

theorem feasible (hu : 40000 ≤ u) (hj : 0 < j) :
    HasRimDesign (family true u) j (u^4) := by
  have pos : 0 < u := by omega
  let b := 2*u^4
  have low : 8*u^40 ≤ b^7*(u^4)^3 := by unfold b; ring_nf; omega
  have high : b^7*(u^4)^3 ≤ 1024*u^40 := by unfold b; ring_nf; omega
  have ha : 0 < 14*j := by omega
  obtain ⟨D,hd,dil,top⟩ := choose_dilation (show 0 < u^40 by positivity) ha
  have bound := (scale hu hj dil low high).2.2.2
  obtain ⟨C,R,rad,cov,mass⟩ := lemma_thirteen (family true u) (b^3) _ ha
  have br : 2 ≤ b^3 := by
    have bp : 2 ≤ b := by unfold b; exact Nat.le_mul_of_pos_right _ (pow_pos pos _)
    exact bp.trans (Nat.le_self_pow (by decide) b)
  have bounds (v) (hv : v ∈ C) : b^3 ≤ R v ∧ R v ≤ 2*(b^3*D) := by
    obtain ⟨d,one,pow,e⟩ := rad v hv
    rw [count hu] at pow
    rw [e]
    exact ⟨(Nat.le_mul_of_pos_right _ one).trans (by omega),
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (top d pow))⟩
  refine ⟨b,D,by unfold b; positivity,hd,by rwa [count hu],by rwa [count hu],
    by rwa [count hu],by rwa [count hu],⟨⟨C,R,bounds,cov,mass,?_,?_⟩⟩⟩
  · intro v hv
    obtain ⟨minr,maxr⟩ := bounds v hv
    have room := enough hu
    have vol := ball_lower true v (show 0 < 2*R v by omega) (by omega)
    calc
      b^4*u^4 = (2*b^3)*u^8 := by unfold b; ring
      _ ≤ (2*R v)*u^8 := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := vol.trans (Nat.le_mul_of_pos_left _ (by decide))
  intro v hv
  exact Or.inr (complete_screen v (br.trans (bounds v hv).1)
    ((show 2 ≤ u by omega).trans (Nat.le_self_pow (by decide) _)))

theorem blocked (hu : 40000 ≤ u) (hj : 0 < j) :
    ¬HasRimDesign (family false u) j (u^4) := by
  rintro ⟨b,D,_,_,dil,_,lo,hi,⟨A⟩⟩
  rw [count hu] at dil lo hi
  obtain ⟨minb,_,_,bound⟩ := scale hu hj dil lo hi
  have pos : 0 < u := by omega
  let z : Space u := (⟨0,by omega⟩,⟨0,by positivity⟩)
  obtain ⟨c,hc,near⟩ := A.cover z
  have near0 := (movement (in_ball.mp near)).1
  simp only [z,Nat.zero_add] at near0
  obtain ⟨minr,maxr⟩ := A.radius c hc
  have m := cap hu false c (s := 2*A.R c) (by omega)
  have small := below_huge hu minb
  have gate := (A.test c hc).resolve_left (by omega)
  have room := enough hu
  have two : 2 ≤ u^4 := (show 2 ≤ u by omega).trans (Nat.le_self_pow (by decide) _)
  have hr := ((two.trans minb).trans (Nat.le_self_pow (by decide : 3 ≠ 0) b)).trans minr
  have cost := matching_cost c hr (by omega) gate
  have more : u^4+1 < u^8 := by
    rw [show u^8 = u^4*u^4 by ring]
    nlinarith
  omega

/-- Same n and E strictly below the high-density threshold. One connected
family separates the two certificates, the other fails even the weaker one. -/
theorem separation (hu : 40000 ≤ u) (hj : 0 < j) :
    Fintype.card (Space u) = u^40 ∧ 1 < u^4 ∧
    (u^4)^3 ≤ Fintype.card (Space u) ∧ (u^4)^13 < (Fintype.card (Space u))^2 ∧
    (family true u).Connected ∧ (family false u).Connected ∧
    ¬HasDesign (family true u) j (u^4) ∧ HasRimDesign (family true u) j (u^4) ∧
    ¬HasRimDesign (family false u) j (u^4) := by
  have pos : 0 < u := by omega
  have hw : 0 < u^8 := by positivity
  rw [count hu]
  refine ⟨rfl,one_lt_pow₀ (by omega) (by decide),?_,?_,connected _ _ _ hw,
    connected _ _ _ hw,no_design hu hj true,feasible hu hj,blocked hu hj⟩
  · rw [← pow_mul]; exact Nat.pow_le_pow_right pos (by decide)
  rw [← pow_mul,← pow_mul]
  exact Nat.pow_lt_pow_right (by omega) (by decide)
end Better.Balls.Strip
