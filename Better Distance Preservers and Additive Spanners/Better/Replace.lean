import Better.Completion
namespace Better.Balls
open Finset
universe u
variable {V : Type u} [Fintype V] {G H : SimpleGraph V} {a b D E K F Q₀ Z : ℕ}
  {I : Initial G H a b D E K F Q₀ Z} {P : Ledger V}

theorem replace_local (G : SimpleGraph V) (bd : Batch.{u} K E b Q₀) (S : Finset V)
    (T : Finset (V × V)) (cap : T.card^2*b^3 ≤ S.card*Q₀^3 ∧ T.card ≤ Q₀^2 ∧ T.card*b^3 ≤ 8*S.card*Q₀)
    (valid : ∀ p ∈ T, ∃ (m : ℕ) (v : Walk (arcs G) p.1 p.2 m),
      G.edist p.1 p.2 = m ∧ ∀ j, j ≤ m → v.atV j ∈ S) :
    ∃ J : SimpleGraph V, J ≤ G ∧ J.edgeSet.ncard ≤ K*E*S.card ∧
      ∀ p ∈ T, J.edist p.1 p.2 ≤ G.edist p.1 p.2 := by
  classical
  let f := fun p : ↥S × ↥S => (p.1.val,p.2.val)
  let Q := univ.filter (fun q => f q ∈ T)
  have count : Q.card ≤ T.card := by
    apply card_le_card_of_injOn f
    · exact fun _ h => (mem_filter.mp h).2
    intro p _ q _ e
    exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e))
  have bound : Q.card^2*b^3 ≤ Fintype.card ↥S * Q₀^3 := by
    rw [Fintype.card_coe]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left count _)).trans cap.1
  obtain ⟨L,sub,eq,cost⟩ := bd (W := ↥S) (G.induce (S : Set V)) Q bound (count.trans cap.2.1)
    (by rw [Fintype.card_coe]; exact (Nat.mul_le_mul_right _ count).trans cap.2.2)
  obtain ⟨J,le,jc,jd⟩ := lift_graph G S sub
  rw [Fintype.card_coe] at cost
  refine ⟨J,le,jc.trans cost,?_⟩
  intro p hp
  obtain ⟨m,w,d,inside⟩ := valid p hp
  have left : p.1 ∈ S := by simpa only [w.first] using inside 0 (by omega)
  have right : p.2 ∈ S := by simpa only [w.last] using inside m le_rfl
  have kept := eq (⟨p.1,left⟩,⟨p.2,right⟩) (mem_filter.mpr ⟨mem_univ _,hp⟩)
  rw [d]
  exact (jd ⟨_,left⟩ ⟨_,right⟩).trans (kept.le.trans (induced_length w S inside left right))

/-- Lemma 24 at the balanced parameters. The output consists solely of
ordinary original graph edges. -/
theorem lemma_twenty_four (I : Initial G H a b D E K F Q₀ Z) (A : Policy I) (bd : Batch.{u} K E b Q₀)
    (valid : I.Valid P) (bound : I.Bounded A P) :
    ∃ L : SimpleGraph V, L ≤ G ∧ L.edgeSet.ncard ≤ K*E*(4^a*Fintype.card V) ∧
      ∀ c, ∀ p ∈ P c, L.edist p.1 p.2 ≤ G.edist p.1 p.2 := by
  classical
  have ex (c : V) : ∃ J : SimpleGraph V, J ≤ G ∧
      J.edgeSet.ncard ≤ K*E*(ball G c (2*I.R c)).card ∧
      ∀ p ∈ P c, J.edist p.1 p.2 ≤ G.edist p.1 p.2 := by
    by_cases hc : c ∈ I.C
    · exact replace_local G bd _ (P c) (I.capacity A bound c hc)
        (fun p hp => (valid c p hp).2)
    exact ⟨⊥,bot_le,by simp,fun p hp => False.elim (hc (valid c p hp).1)⟩
  choose J sub size paid using ex
  refine ⟨⨆ c ∈ I.C, J c,iSup₂_le (fun c _ => sub c),?_,?_⟩
  · apply (union_bound I.C J).trans
    apply le_trans _ (Nat.mul_le_mul_left (K*E) I.mass)
    rw [mul_sum]
    exact sum_le_sum (fun c _ => size c)
  intro c p hp
  have inc : J c ≤ ⨆ d ∈ I.C, J d := le_iSup₂_of_le c (valid c p hp).1 le_rfl
  exact (SimpleGraph.edist_anti inc).trans (paid c p hp)

def ErrorBound (b D F : ℕ) := 2*radiusCost b D + allowance b D F

theorem finish (I : Initial G H a b D E K F Q₀ Z) (A : Policy I) (hb : 0 < b) (bd : Batch.{u} K E b Q₀) :
    ∃ J : SimpleGraph V, Spans G J (2*radiusCost b D + A.limit) ∧
      J.edgeSet.ncard ≤ (1+2*K*E)*(4^a*Fintype.card V) := by
  classical
  obtain ⟨P,valid,bound,doneP⟩ := completion I A hb univ
  obtain ⟨L,le,cost,pay⟩ := lemma_twenty_four I A bd valid bound
  let J := H ⊔ L
  have ij : H ≤ J := le_sup_left
  have lj : L ≤ J := le_sup_right
  have realized (c) (p) (h : p ∈ P c) : J.edist p.1 p.2 ≤ G.edist p.1 p.2 :=
    (SimpleGraph.edist_anti lj).trans (pay c p h)
  refine ⟨J,?_,?_⟩
  · apply lemma_nineteen (B := I.B) (D := radiusCost b D) (A := A.limit)
      (sup_le I.sub le)
    · intro c r hc u v hu hv
      exact (SimpleGraph.edist_anti ij).trans (I.guardB c r hc u v hu hv)
    · intro c r hc x hx y hy
      exact (SimpleGraph.edist_anti ij).trans (I.cheapB c r hc x hx y hy)
    intro x y fx fy
    by_cases hr : G.Reachable x y
    · obtain ⟨w,e⟩ := hr.exists_walk_length_eq_edist
      have p := doneP (x,y) (mem_univ _) fx fy w.length e.symm
      rw [← e,← Nat.cast_add]
      exact p.realize ij realized
    rw [SimpleGraph.edist_eq_top_of_not_reachable hr,top_add]
    exact le_top
  · unfold J
    rw [SimpleGraph.edgeSet_sup]
    apply (Set.ncard_union_le _ _).trans
    exact (Nat.add_le_add I.size cost).trans (by ring_nf; exact le_rfl)

theorem scaled_spanner (G : SimpleGraph V) (ha : 0 < a) (hb : 0 < b) (hz : 0 < Z)
    (dil : ∀ d : ℕ, d^a ≤ Fintype.card V → d ≤ D)
    (speed : Z^2 ≤ b^3*Q₀*E) (balance : 8*Fintype.card V ≤ b^3*Z*Q₀^2)
    (bd : Batch.{u} K E b Q₀) (inner : Internal.{u} (Fintype.card V) K F E) :
    ∃ J : SimpleGraph V, Spans G J (ErrorBound b D F) ∧
      J.edgeSet.ncard ≤ (1+2*K*E)*(4^a*Fintype.card V) := by
  obtain ⟨H,⟨I⟩⟩ := lemma_sixteen G ha speed dil hb bd inner
  exact finish I (standard I hb hz balance) hb bd

/-- Balanced finite form of Theorem 12. -/
theorem finite_spanner (G : SimpleGraph V) (ha : 0 < a) (hb : 0 < b) (he : 0 < E)
    (dil : ∀ d : ℕ, d^a ≤ Fintype.card V → d ≤ D)
    (balance : 8*Fintype.card V ≤ b^7*E^3)
    (bd : Budget.{u} K E b) (inner : Internal.{u} (Fintype.card V) K F E) :
    ∃ J : SimpleGraph V, Spans G J (ErrorBound b D F) ∧
      J.edgeSet.ncard ≤ (1+2*K*E)*(4^a*Fintype.card V) := by
  apply scaled_spanner G ha hb (Nat.mul_pos (pow_pos hb 2) he) dil _ _ (toBatch hb bd) inner
  · ring_nf; exact le_rfl
  · exact balance.trans (by ring_nf; exact le_rfl)
end Better.Balls
