import Better.RimCost
namespace Better.Balls
open Finset
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {a b D E K F : ℕ}

/-- Graph-only sufficient conditions on an all-large cover. These are
checked before choosing any spanner, shortest-path trees or ledger. -/
structure RimDesign (G : SimpleGraph V) (a b D E : ℕ) where
  C : Finset V
  R : V → ℕ
  radius : ∀ v ∈ C, b^3 ≤ R v ∧ R v ≤ 2*(b^3*D)
  cover : ∀ x, ∃ v ∈ C, x ∈ ball G v (R v)
  mass : ∑ v ∈ C, (ball G v (2*R v)).card ≤ 4^a*Fintype.card V
  large : ∀ v ∈ C, b^4*E ≤ 64*(ball G v (2*R v)).card
  test : ∀ c ∈ C,
    b^4*E^2 ≤ 64*(ball G c (2*R c)).card ∨
    Screen G c (R c) E

theorem RimDesign.start (A : RimDesign G a b D E)
    (inner : Internal.{u} (Fintype.card V) K F E) :
    ∃ (H : SimpleGraph V) (I : Initial G H a b D E K F (b*E) (b^2*E)),
      I.C = A.C ∧ I.R = A.R ∧ I.B = ∅ := by
  classical
  choose J err hJ using fun v => install_large G v (A.R v) inner
  let H := ⨆ v ∈ A.C, J v
  have le (v) (hv : v ∈ A.C) : J v ≤ H := le_iSup₂_of_le v hv le_rfl
  have volume (v) (hv : v ∈ A.C) :
      b^3*(b*E) ≤ 64*(ball G v (2*A.R v)).card := by
    rw [← mul_assoc,← pow_succ]
    exact A.large v hv
  refine ⟨H,⟨A.C,∅,A.R,err,iSup₂_le (fun v _ => (hJ v).1),?_,A.mass,
    A.radius,volume,fun x => .inl (A.cover x),?_,?_,?_,?_,?_⟩,rfl,rfl,rfl⟩
  · apply (union_bound A.C J).trans
    apply le_trans _ (Nat.mul_le_mul_left _ A.mass)
    rw [mul_sum]
    exact sum_le_sum (fun v _ => (hJ v).2.1)
  · intro _ _ h; cases h
  · intro _ _ h; cases h
  · intro v hv x hx y hy
    have upper := (A.radius v hv).2
    exact (SimpleGraph.edist_anti (le v hv)).trans (((hJ v).2.2.1 x hx y hy).trans
      (ENat.natCast_le_natCast.mpr (by omega)))
  · intro v hv x y
    exact (SimpleGraph.edist_anti (le v hv)).trans ((hJ v).2.2.2.1 x y)
  · intro v hv
    exact scale_error (by ring_nf; exact le_rfl) (volume v hv) (hJ v).2.2.2.2

theorem RimDesign.finite (A : RimDesign G a b D E) (hb : 0 < b) (he : 0 < E)
    (bal : 8*Fintype.card V ≤ b^7*E^3)
    (inner : Internal.{u} (Fintype.card V) K F E) :
    ∃ J : SimpleGraph V, Spans G J (ErrorBound b D F) ∧
      J.edgeSet.ncard ≤ (1+(K+6)*E)*(4^a*Fintype.card V) := by
  obtain ⟨H,I,centers,radii,empty⟩ := A.start inner
  have test (c) (hc : c ∈ I.C) : LowDeficit I c ∨ Gate I c := by
    have mc : c ∈ A.C := centers ▸ hc
    rcases A.test c mc with huge|screen
    · left
      apply low_of_volume (bal.trans (by ring_nf; exact le_rfl))
      unfold Initial.region
      rwa [radii]
    exact Or.inr (Screen.gate (by rwa [radii]))
  obtain ⟨J,_,ok,cost⟩ := rim_spanner I hb (Nat.mul_pos (pow_pos hb 2) he) test
  exact ⟨J,ok empty,cost⟩

def Design.forgetPacking (A : Design G a b D E) : RimDesign G a b D E :=
  ⟨A.C,A.R,A.radius,A.cover,A.mass,A.large,fun c hc => (A.test c hc).imp id And.left⟩

end Better.Balls
