import Better.Prepared
namespace Better.Balls
open Finset
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {a b D E K F : ℕ}

/-- Graph-only sufficient conditions on an all-large cover. These are
checked before choosing any spanner, shortest-path trees or ledger. -/
structure Design (G : SimpleGraph V) (a b D E : ℕ) where
  C : Finset V
  R : V → ℕ
  key : V → ℕ
  radius : ∀ v ∈ C, b^3 ≤ R v ∧ R v ≤ 2*(b^3*D)
  cover : ∀ x, ∃ v ∈ C, x ∈ ball G v (R v)
  mass : ∑ v ∈ C, (ball G v (2*R v)).card ≤ 4^a*Fintype.card V
  large : ∀ v ∈ C, b^4*E ≤ 64*(ball G v (2*R v)).card
  test : ∀ c ∈ C,
    b^4*E^2 ≤ 64*(ball G c (2*R c)).card ∨
    (Screen G c (R c) E ∧
      ∀ U : Finset V, U ⊆ C → c ∉ U → (∀ d ∈ U, key d ≤ key c) →
        (U : Set V).PairwiseDisjoint (fun d => ball G d (2*R d)) →
        U.card^2 ≤ (ball G c (2*R c)).card*E^2)

theorem install_large (G : SimpleGraph V) (v : V) (r : ℕ)
    (inner : Internal.{u} (Fintype.card V) K F E) :
    ∃ (J : SimpleGraph V) (e : ℕ), J ≤ G ∧
      J.edgeSet.ncard ≤ (1+K*E)*(ball G v (2*r)).card ∧
      (∀ x ∈ ball G v (2*r), ∀ y ∈ ball G v (2*r), J.edist x y ≤ ↑(4*r)) ∧
      Local G J (ball G v (2*r)) e ∧ e^2*E ≤ F^2*(ball G v (2*r)).card := by
  obtain ⟨T,le,tc,treeDist⟩ := tree G v (2*r)
  obtain ⟨J,e,sub,cost,er,app⟩ := large_local inner G (ball G v (2*r))
  refine ⟨T ⊔ J,e,sup_le le sub,?_,?_,
    fun u w => (SimpleGraph.edist_anti le_sup_right).trans (app u w),er⟩
  · rw [SimpleGraph.edgeSet_sup,add_mul,one_mul]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add tc cost)
  intro x hx y hy
  apply (SimpleGraph.edist_anti (show T ≤ T ⊔ J from le_sup_left)).trans
  have xdist : T.edist x v ≤ ↑(2*r) := by
    rw [SimpleGraph.edist_comm,treeDist x hx]
    exact in_ball.mp hx
  exact combine xdist ((treeDist y hy).le.trans (in_ball.mp hy)) (by omega)

theorem Design.start (A : Design G a b D E)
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

theorem Design.finite (A : Design G a b D E) (hb : 0 < b) (he : 0 < E)
    (bal : 8*Fintype.card V ≤ b^7*E^3)
    (inner : Internal.{u} (Fintype.card V) K F E) :
    ∃ J : SimpleGraph V, Spans G J (ErrorBound b D F) ∧
      J.edgeSet.ncard ≤ (1+(K+6)*E)*(4^a*Fintype.card V) := by
  obtain ⟨H,I,centers,radii,_⟩ := A.start inner
  apply prepared_spanner I A.key hb (Nat.mul_pos (pow_pos hb 2) he)
  intro c hc
  have mc : c ∈ A.C := centers ▸ hc
  rcases A.test c mc with huge|⟨screen,pack⟩
  · left
    apply low_of_volume (bal.trans (by ring_nf; exact le_rfl))
    unfold Initial.region
    rwa [radii]
  refine Or.inr ⟨Screen.gate (by rwa [radii]),?_⟩
  intro U orig
  have ds := orig.2.2.2
  unfold Initial.region at ds ⊢
  rw [radii] at ds ⊢
  exact pack U (by rw [← centers]; exact orig.1) (orig.avoid hc) orig.2.1 ds
end Better.Balls
