import ClusterDiameter

namespace Better.Balls
open Finset
universe u
variable {V : Type u} [Fintype V] {G H : SimpleGraph V} {b a D E K F r s : ℕ}

/-- Drop the auxiliary cardinality ceiling by choosing its free parameter locally. -/
theorem local_cube (conj : Conjecture.{u} K) (he : 0 < E) (G : SimpleGraph V)
    (P : Finset (V × V)) (cap : P.card^2 ≤ Fintype.card V * E^3) :
    ∃ J : SimpleGraph V, J ≤ G ∧ (∀ p ∈ P, J.edist p.1 p.2 = G.edist p.1 p.2) ∧
      J.edgeSet.ncard ≤ 2*K*E*Fintype.card V := by
  apply budget_of_conjecture (b := P.card) conj he G P cap
  exact (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
    (Nat.le_mul_of_pos_right _ (pow_pos he _))

theorem printed_boundary (conj : Conjecture.{u} K) (he : 0 < E) (v : V)
    (thin : (layer G v s).card^4 ≤ (ball G v s).card*E^3) :
    Boundary G v s E (2*K+internalK a) := by
  classical
  let S := ball G v s
  let A := S.attach.filter (fun x => x.val ∈ layer G v s)
  have cnt : A.card ≤ (layer G v s).card :=
    card_le_card_of_injOn Subtype.val (fun _ h => (mem_filter.mp h).2)
      (fun _ _ _ _ h => Subtype.ext h)
  have cap : (A ×ˢ A).card^2 ≤ Fintype.card ↥S * E^3 := by
    rw [Fintype.card_coe,card_product,← sq,← pow_mul]
    exact (Nat.pow_le_pow_left cnt 4).trans thin
  obtain ⟨J,sub,jp,jc⟩ := local_cube (V := ↥S) conj he (G.induce (S : Set V)) (A ×ˢ A) cap
  rw [Fintype.card_coe] at jc
  refine ⟨J,sub,jc.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))),?_⟩
  intro x y hx hy
  exact jp (x,y) (mem_product.mpr ⟨mem_filter.mpr ⟨mem_attach _ _,hx⟩,
    mem_filter.mpr ⟨mem_attach _ _,hy⟩⟩)


/-- Literal r-dependent large test, one chosen layer per remaining center,
and the original three initialization operations. No global balance. -/
theorem printed_sixteen (conj : Conjecture.{u} K) (G : SimpleGraph V)
    (ha : 0 < a) (he : 0 < E)
    (dil : ∀ d : ℕ, d^a ≤ Fintype.card V → d ≤ D) (b : ℕ) :
    ∃ (H : SimpleGraph V)
      (I : Initial G H a b D E (2*K+internalK a) (internalFactor D) (b*E) (b^2*E)),
      H.edgeSet.ncard ≤ (1+(2*K+internalK a)*E)*(4^a*Fintype.card V) ∧ Classified I (fun r m => PrintedLarge r E m) := by
  have inner : AtVolume.{u} (Fintype.card V) (2*K+internalK a) (internalFactor D)
      (b*E) E b (b^2*E) := by
    intro W inst L sz vol
    obtain ⟨J,d,span,cost,err⟩ := internal_proved ha he dil L sz
    exact ⟨J,d,span,cost.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))),
      scale_error (by ring_nf;exact le_rfl) vol err⟩
  have choice (v : V) (r : ℕ) (_ : b^3 ≤ r) (_ : r ≤ 2*(b^3*D))
      (small : ¬ PrintedLarge r E (ball G v (2*r)).card) :
      GuardChoice G v r E (2*K+internalK a) := by
    obtain ⟨s,lo,hi,thin⟩ := (lemma_fourteen G v r E).resolve_left small
    exact ⟨s,lo,hi,thin,printed_boundary conj he v thin⟩
  obtain ⟨H,I,S,s,cover,mass,rad,big,guards,thin⟩ :=
    cover_wide G le_rfl ha dil inner (fun r m => PrintedLarge r E m)
      (fun _ _ lo large => printed_volume lo large) choice
  exact ⟨H,I,I.size,S,s,cover,mass,rad,big,guards,thin⟩
end Better.Balls
