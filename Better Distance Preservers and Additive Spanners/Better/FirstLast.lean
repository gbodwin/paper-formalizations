import Better.SmallDemand
namespace Better.Balls
open Finset
variable {V : Type*} [Fintype V] {G H : SimpleGraph V} {a b D E K F : ℕ} {x y : V} {n : ℕ}
  {I : Initial G H a b D E K F (b*E) (b^2*E)} {P : Ledger V}

namespace Track
variable (t : Track I x y n) {q : Piece V}

/-- For a coarser internal spanner the first and last charged clusters
already give enough new vertices. No approximation hypothesis is used. -/
theorem whole_new (hq : q ∈ t.Q)
    (violate : ¬Price G H P x y (n+12*radiusCost b D)) :
    ∃ s ∈ t.Q, ∀ z ∈ I.area s, z ∉ I.score P q.center := by
  classical
  by_contra! bad
  obtain ⟨u,hu,first⟩ := exists_min_image t.Q Piece.a ⟨q,hq⟩
  obtain ⟨v,hv,last⟩ := exists_max_image t.Q Piece.b ⟨q,hq⟩
  have p := t.legal q hq
  have l := t.legal u hu
  have r := t.legal v hv
  have qn := p.nonempty.le.trans p.bound
  have un := l.nonempty.le.trans l.bound
  have vn := r.bound
  have uq := first _ hq
  have qv := p.nonempty.le.trans (last _ hq)
  have pre : t.interval 0 u.a = ∅ := by
    apply eq_empty_of_forall_notMem
    intro s hs
    obtain ⟨m,_,bound⟩ := mem_filter.mp hs
    exact (t.legal s m).nonempty.not_ge (bound.trans (first _ m))
  have suf : t.interval v.b n = ∅ := by
    apply eq_empty_of_forall_notMem
    intro s hs
    obtain ⟨m,bound,_⟩ := mem_filter.mp hs
    exact (t.legal s m).nonempty.not_ge ((last _ m).trans bound)
  have access := t.walk_cost 0 u.a (Nat.zero_le _) un t.at_zero (t.at_left hu)
  have leave := t.walk_cost v.b n vn le_rfl (t.at_right hv) t.at_end
  rw [pre,sum_empty,add_zero,Nat.sub_zero,t.w.first] at access
  rw [suf,sum_empty,add_zero,t.w.last] at leave
  obtain ⟨z,hz,old⟩ := bad u hu
  obtain ⟨z',hz',old'⟩ := bad v hv
  have a := bridge (s := u) (q := q) p.selected l.selected (t.start_in hu)
    (t.start_in hq) hz old (segment_distance t.dist t.w uq qn)
  have ds := segment_distance t.dist t.w qv vn
  rw [SimpleGraph.edist_comm] at ds
  have b' := bridge (s := v) (q := q) p.selected r.selected (t.end_in hv)
    (t.start_in hq) hz' old' ds
  exact violate (Price.add (Price.add (.real access) a le_rfl)
    (Price.add b'.rev (.real leave) le_rfl) (by omega))

theorem whole_gain (hq : q ∈ t.Q)
    (violate : ¬Price G H P x y (n+12*radiusCost b D)) :
    (I.score P q.center).card * 64 + b^4*E ≤ (I.score (t.buy P) q.center).card * 64 := by
  classical
  obtain ⟨s,hs,new⟩ := t.whole_new hq violate
  have inc : I.area s ⊆ I.score (t.buy P) q.center \ I.score P q.center :=
    fun z hz => mem_sdiff.mpr ⟨t.lemma_twenty_three P hq hs hz,new z hz⟩
  have v := I.volume _ (t.legal s hs).selected
  rw [show b^3*(b*E) = b^4*E by ring] at v
  have grow := v.trans (Nat.mul_le_mul_left _ (card_le_card inc))
  rw [Nat.mul_comm 64] at grow
  apply (Nat.add_le_add_left grow _).trans
  rw [Nat.add_comm,← Nat.add_mul,card_sdiff_add_card_eq_card (I.score_mono _ (t.buy_mono P))]
end Track

def firstLast (I : Initial G H a b D E K F (b*E) (b^2*E)) (hb : 0 < b) (he : 0 < E)
    (balance : 512*Fintype.card V ≤ b^6*E^3) : Policy I where
  units := b^4*E
  factor := 64
  limit := 12*radiusCost b D
  gain t _ hq viol := t.whole_gain hq viol
  cap := by
    intro M k big cost
    have narrow : 8*k ≤ b^2*E^2 := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (pow_pos hb 4) he)
      calc
        _ = 8*(k*(b^4*E)) := by ring
        _ ≤ 8*(Fintype.card V*64) := Nat.mul_le_mul_left _ cost
        _ = 512*Fintype.card V := by ring
        _ ≤ _ := balance.trans (by ring_nf; exact le_rfl)
    rw [show b^3*(b*E) = b^4*E by ring] at big
    have lin : k*b^3 ≤ 8*M*(b*E) := by
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 8)
      calc
        _ = (8*k)*b^3 := by ring
        _ ≤ _ := (Nat.mul_le_mul_right _ narrow).trans (by
          convert Nat.mul_le_mul_right (b*E) big using 1 <;> ring)
    refine ⟨?_,by rw [mul_pow]; omega,lin⟩
    have h : k^2 ≤ M*E^3 := by
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 64)
      calc
        _ = (8*k)^2 := by ring
        _ ≤ _ := (Nat.pow_le_pow_left narrow 2).trans (by
          convert Nat.mul_le_mul_right (E^3) big using 1 <;> ring)
    exact (Nat.mul_le_mul_right _ h).trans (by ring_nf; exact le_rfl)
end Better.Balls
