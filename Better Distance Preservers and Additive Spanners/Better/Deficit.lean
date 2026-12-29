import Better.Portal
namespace Better.Balls
open Finset
variable {V : Type*} [Fintype V] {G H : SimpleGraph V} {a b D E K F Q₀ Z : ℕ}
  {I : Initial G H a b D E K F Q₀ Z} {c : V} {P : Ledger V}
  {W : OrderPlan I}

/-- The baseline is the initial score, even if the cluster has never been
charged. Only the increase can fund tickets. -/
theorem Generated.credit (run : Generated I W P) (hb : 0 < b) (hz : 0 < Z) (c : V) :
    (P c).card * (b^3*Z) + (I.score (fun _ => ∅) c).card ≤ (I.score P c).card := by
  classical
  induction run with
  | empty => simp
  | @buy B x y n prev t fx fy order av viol ih =>
    by_cases hit : ∃ q ∈ t.Q, q.center = c
    · obtain ⟨q,hq,rfl⟩ := hit
      have one : t.tickets q.center ⊆ {(t.w.atV q.a,t.w.atV q.b)} := by
        intro p hp
        obtain ⟨u,hu,eq,rfl⟩ := (t.has_ticket _ _).mp hp
        rw [t.inject hu hq eq]
        exact mem_singleton_self _
      have count : (t.buy B q.center).card ≤ (B q.center).card+1 :=
        (card_union_le _ _).trans (Nat.add_le_add_left ((card_le_card one).trans (by simp)) _)
      have gain := t.gain hb hz hq viol
      unfold quota at gain
      rw [← Nat.add_mul] at gain
      have step := Nat.le_of_mul_le_mul_right gain
        (show 0 < multiplicity D by unfold multiplicity; omega)
      apply (Nat.add_le_add_right (Nat.mul_le_mul_right _ count) _).trans
      rw [add_mul,one_mul]
      omega
    have small : t.buy B c ⊆ B c := by
      intro p hp
      rcases (t.bought B c p).mp hp with h|h
      · exact h
      obtain ⟨q,hq,e,_⟩ := (t.has_ticket c p).mp h
      exact False.elim (hit ⟨q,hq,e⟩)
    exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ (card_le_card small)) _).trans
      (ih.trans (card_le_card (I.score_mono _ (t.buy_mono _))))

def LowDeficit (I : Initial G H a b D E K F Q₀ Z) (c : V) : Prop :=
  (Fintype.card V - (I.score (fun _ => ∅) c).card)^2 ≤
    (I.region c).card * E^2 * (b^3*Z)^2

theorem Generated.few (run : Generated I W P) (hb : 0 < b) (hz : 0 < Z)
    (small : LowDeficit I c) : (P c).card^2 ≤ (I.region c).card*E^2 := by
  have gap := (run.credit hb hz c).trans (card_le_univ _)
  have low := Nat.le_sub_of_add_le gap
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (Nat.mul_pos (pow_pos hb 3) hz) 2)
  rw [← mul_pow]
  exact (Nat.pow_le_pow_left low 2).trans small

theorem low_of_volume (bal : 8*Fintype.card V ≤ b^3*Z*(b*E)^2)
    (huge : b^4*E^2 ≤ 64*(I.region c).card) : LowDeficit I c := by
  unfold LowDeficit
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 64)
  calc
    _ ≤ 64*(Fintype.card V)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) 2)
    _ = (8*Fintype.card V)^2 := by ring
    _ ≤ (b^3*Z*(b*E)^2)^2 := Nat.pow_le_pow_left bal _
    _ = b^4*E^2*(E^2*(b^3*Z)^2) := by ring
    _ ≤ 64*(I.region c).card*(E^2*(b^3*Z)^2) := Nat.mul_le_mul_right _ huge
    _ = _ := by ring

theorem Generated.replace_few (run : Generated I W P)
    (small : (P c).card^2 ≤ (I.region c).card*E^2) :
    ∃ J ≤ G, J.edgeSet.ncard ≤ 6*E*(I.region c).card ∧
      ∀ p ∈ P c, J.edist p.1 p.2 ≤ G.edist p.1 p.2 := by
  let S := I.region c
  let T := restrictPairs S (P c)
  have cnt : T.card^2 ≤ Fintype.card ↥S*E^2 := by
    rw [Fintype.card_coe]
    exact (Nat.pow_le_pow_left (restrict_size _ _) _).trans small
  obtain ⟨J,sub,keep,cost⟩ := hub_residual (V := ↥S) (G.induce (S : Set V)) T T ∅ E
    (by simp) cnt (fun _ h hn => (hn h).elim)
  obtain ⟨L,le,lc,dist⟩ := lift_graph G S sub
  refine ⟨L,le,lc.trans (by rwa [Fintype.card_coe] at cost),?_⟩
  intro p hp
  obtain ⟨n,w,d,inside⟩ := (run.valid c p hp).2
  have l : p.1 ∈ S := by simpa only [w.first] using inside 0 (by omega)
  have r : p.2 ∈ S := by simpa only [w.last] using inside n le_rfl
  have paid := keep (⟨p.1,l⟩,⟨p.2,r⟩) (restrict_mem.mpr hp)
  rw [d]
  exact (dist ⟨_,l⟩ ⟨_,r⟩).trans (paid.le.trans (induced_length w S inside l r))

/-- A pre-purchase test, independent of all subsequent paths and ledgers. -/
def Prepared (I : Initial G H a b D E K F Q₀ Z) (key : V → ℕ) : Prop :=
  ∀ c ∈ I.C, LowDeficit I c ∨ (Gate I c ∧ SparseOrigins I key c)

theorem Generated.realize (run : Generated I W P) (hb : 0 < b) (hz : 0 < Z)
    (ready : Prepared I W.key) :
    ∃ L ≤ G, L.edgeSet.ncard ≤ 6*E*(4^a*Fintype.card V) ∧
      ∀ c, ∀ p ∈ P c, L.edist p.1 p.2 ≤ G.edist p.1 p.2 := by
  classical
  have ex (c : V) : ∃ J ≤ G, J.edgeSet.ncard ≤ 6*E*(I.region c).card ∧
      ∀ p ∈ P c, J.edist p.1 p.2 ≤ G.edist p.1 p.2 := by
    by_cases hc : c ∈ I.C
    · rcases ready c hc with low|⟨gate,sparse⟩
      · exact run.replace_few (run.few hb hz low)
      exact run.replace hc gate sparse
    exact ⟨⊥,bot_le,by simp,fun p hp => False.elim (hc (run.valid c p hp).1)⟩
  choose J sub size paid using ex
  refine ⟨⨆ c ∈ I.C, J c,iSup₂_le (fun c _ => sub c),?_,?_⟩
  · apply (union_bound I.C J).trans
    apply le_trans _ (Nat.mul_le_mul_left (6*E) I.mass)
    rw [mul_sum]
    exact sum_le_sum (fun c _ => size c)
  intro c p hp
  have inc : J c ≤ ⨆ d ∈ I.C, J d := le_iSup₂_of_le c (run.valid c p hp).1 le_rfl
  exact (SimpleGraph.edist_anti inc).trans (paid c p hp)
end Better.Balls
