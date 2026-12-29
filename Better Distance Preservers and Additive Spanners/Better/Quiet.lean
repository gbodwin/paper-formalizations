import Better.Spine
namespace Better.Balls.Strip
open Finset
variable {u j b D : ℕ}

theorem quiet (p : Bool) (hu : 40000 ≤ u) (hj : 0 < j) :
    ∃ b D : ℕ, 0 < b ∧ 0 < D ∧ D^(14*j) ≤ u^40 ∧
      (∀ d : ℕ, d^(14*j) ≤ u^40 → d ≤ D) ∧
      8*u^40 ≤ b^7*(u^4)^3 ∧ b^7*(u^4)^3 ≤ 1024*u^40 ∧
      ∃ (H : SimpleGraph (Space u))
        (I : Initial (family p u) H (14*j) b D (u^4) 2 1 (b*u^4) (b^2*u^4)),
        I.B = ∅ ∧ Spans (family p u) H 2 ∧
        ∀ W P, Generated I W P → P = fun _ => ∅ := by
  classical
  have pos : 0 < u := by omega
  let b := 2*u^4
  have low : 8*u^40 ≤ b^7*(u^4)^3 := by unfold b; ring_nf; omega
  have high : b^7*(u^4)^3 ≤ 1024*u^40 := by unfold b; ring_nf; omega
  have ha : 0 < 14*j := by omega
  obtain ⟨D,hd,dil,top⟩ := choose_dilation (show 0 < u^40 by positivity) ha
  have bound := (scale hu hj dil low high).2.2.2
  obtain ⟨C,R,rad,cov,mass⟩ := lemma_thirteen (family p u) (b^3) _ ha
  have br : 2 ≤ b^3 := by
    have bp : 2 ≤ b := by unfold b; exact Nat.le_mul_of_pos_right _ (pow_pos pos _)
    exact bp.trans (Nat.le_self_pow (by decide) b)
  have bounds (v) (hv : v ∈ C) : b^3 ≤ R v ∧ R v ≤ 2*(b^3*D) := by
    obtain ⟨d,one,pow,e⟩ := rad v hv
    rw [count hu] at pow
    rw [e]
    exact ⟨(Nat.le_mul_of_pos_right _ one).trans (by omega),
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (top d pow))⟩

  let G := family p u
  let d : Fin (u^8) := ⟨0,by positivity⟩
  let T := spine (u^32-1) d
  choose J sub cost exactRoot using fun c => tree G c (2*R c)
  let H := T ⊔ ⨆ c ∈ C, J c
  have inc : T ≤ H := le_sup_left
  have js (c) (hc : c ∈ C) : J c ≤ H :=
    le_trans (le_iSup₂_of_le c hc le_rfl) le_sup_right
  have sp : Spans G H 2 :=
    ⟨sup_le (easy p _ d).1 (iSup₂_le (fun v _ => sub v)),
      fun x y => (SimpleGraph.edist_anti inc).trans ((easy p _ d).2 x y)⟩
  have sz : H.edgeSet.ncard ≤ (1+2*u^4)*(4^(14*j)*Fintype.card (Space u)) := by
    have a : (⨆ c ∈ C, J c).edgeSet.ncard ≤ 4^(14*j)*Fintype.card (Space u) :=
      (union_bound C J).trans ((sum_le_sum (fun v _ => cost v)).trans mass)
    unfold H
    rw [SimpleGraph.edgeSet_sup,add_mul 1,one_mul,add_comm (4^(14*j)*_)]
    apply (Set.ncard_union_le _ _).trans
    apply Nat.add_le_add _ a
    apply (sparse _ d).trans
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (pow_pos pos _))
      (Nat.le_mul_of_pos_left _ (by positivity))
  have vol (v) (hv : v ∈ C) :
      b^3*(b*u^4) ≤ 64*(ball G v (2*R v)).card := by
    obtain ⟨minr,maxr⟩ := bounds v hv
    have room := enough hu
    have hit := ball_lower p v (show 0 < 2*R v by omega) (by omega)
    calc
      b^3*(b*u^4) = (2*b^3)*u^8 := by unfold b; ring
      _ ≤ (2*R v)*u^8 := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := hit.trans (Nat.le_mul_of_pos_left _ (by decide))
  have bp : 0 < b := by unfold b; positivity
  have budget : 2 ≤ allowance b D 1 := by
    have z : 0 < b^3*D := by positivity
    unfold allowance reachCost radiusCost
    omega
  refine ⟨b,D,bp,hd,dil,top,low,high,H,
    ⟨C,∅,R,fun _ => 2,sp.1,sz,mass,bounds,vol,fun x => .inl (cov x),
      ?_,?_,?_,?_,?_⟩,rfl,sp,fun W P run => no_purchases run d inc budget⟩
  · intro _ _ h; cases h
  · intro _ _ h; cases h
  · intro v hv x hx y hy
    have upper := (bounds v hv).2
    apply (SimpleGraph.edist_anti (js v hv)).trans
    have left : (J v).edist x v ≤ ↑(2*R v) := by
      rw [SimpleGraph.edist_comm,exactRoot v x hx]
      exact in_ball.mp hx
    exact combine left ((exactRoot v y hy).le.trans (in_ball.mp hy)) (by omega)
  · intro v _ x y
    let S := ball G v (2*R v)
    let f : G.induce (S : Set _) →g G := ⟨Subtype.val,fun {_ _} h => SimpleGraph.induce_adj.mp h⟩
    exact (sp.2 _ _).trans (add_le_add (map_dist f x y) le_rfl)
  · intro v hv
    obtain ⟨minr,maxr⟩ := bounds v hv
    have room := enough hu
    have big := ball_lower p v (show 0 < 2*R v by omega) (by omega)
    apply scale_error (b := b) (Q₀ := b*u^4) (Z := b^2*u^4) (E := u^4) (e := 2) (F := 1) (by ring_nf; exact le_rfl) (vol v hv)
    have small : 2^2*u^4 ≤ (2*R v)*u^8 :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right pos (by decide))
    simpa using small.trans big
end Better.Balls.Strip
