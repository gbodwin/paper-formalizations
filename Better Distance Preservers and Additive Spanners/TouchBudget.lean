import TouchCount
namespace Better.Balls
open Finset Contact
variable {V : Type*} [Fintype V] {G H J : SimpleGraph V} {a b D E K F Q₀ Z : ℕ}
  {I : Initial G H a b D E K F Q₀ Z} {c : V} {P : Ledger V} {L : List (Finset V)}

theorem Sweep.pool_credit (hb : 0 < b) (he : 0 < E) {hz : b^2*E ≤ Z}
    (run : Sweep (I.padded hz) P J L) (hc : c ∈ I.C) :
    incidences I c L * (b^3*Z) + (I.pool (fun _ => ∅) c).card ≤ (I.pool P c).card := by
  classical
  induction run with
  | start => simp [incidences,hits]
  | @buy P J L x y n prev t fx fy av fail opt T inc sub cost path ih =>
    let t₀ : Track I x y n :=
      ⟨t.w,t.Q,t.dist,t.legal,t.starts,t.ord,t.cover,t.inject⟩
    change hits (I.region c) (heads H t₀.w :: L) * (b^3*Z) +
      (I.pool (fun _ => ∅) c).card ≤ (I.pool (t₀.buy P) c).card
    unfold incidences at ih
    rw [hits]
    split
    · next h =>
        obtain ⟨v,hv⟩ := h
        obtain ⟨vc,head⟩ := mem_inter.mp hv
        obtain ⟨q,hq,vq⟩ := t₀.head_piece head
        have fail' : ¬Price G H P x y (n+2*poolReach b D F) :=
          fun h => fail (h.weaken (Nat.add_le_add_left (pool_room b D F) _))
        have g := t₀.pool_gain hb ((Nat.mul_pos (pow_pos hb 2) he).trans_le hz)
          hc ⟨v,vc,vq⟩ hq fail'
        unfold quota at g
        rw [← Nat.add_mul] at g
        have r := Nat.le_of_mul_le_mul_right g
          (show 0 < multiplicity D by unfold multiplicity; omega)
        rw [add_mul,one_mul]
        omega
    · rw [zero_add]
      exact ih.trans (card_le_card (I.pool_mono c (t₀.buy_mono P)))

noncomputable def Initial.room (I : Initial G H a b D E K F Q₀ Z) (c : V) :=
  Fintype.card V - (I.pool (fun _ => ∅) c).card

theorem Sweep.pooled_contacts (hb : 0 < b) (he : 0 < E) {hz : b^2*E ≤ Z}
    (run : Sweep (I.padded hz) P J L) :
    2*total L * (b^3*Z)^2 ≤ ∑ c ∈ I.C, (I.room c)^2 := by
  have cnt : 2*total L ≤ ∑ c ∈ I.C, (incidences I c L)^2 :=
    contact_count (I.padded hz) L run.head_cover
  apply (Nat.mul_le_mul_right _ cnt).trans
  rw [sum_mul]
  apply sum_le_sum
  intro c hc
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (Nat.le_sub_of_add_le ((run.pool_credit hb he hc).trans
    (card_le_univ _))) _

def PrefixBudget (I : Initial G H a b D E K F Q₀ Z) : Prop :=
  ∀ P J L, Sweep I P J L → total L ≤ Fintype.card V*E^2

theorem PrefixBudget.completed (h : PrefixBudget I) : Contacts I :=
  fun P J L run _ => h P J L run

theorem contacts_of_rooms (hb : 0 < b) (he : 0 < E) (hz : b^2*E ≤ Z)
    (cap : ∑ c ∈ I.C, (I.room c)^2 ≤ 2*(Fintype.card V*E^2)*(b^3*Z)^2) :
    PrefixBudget (I.padded hz) := by
  intro P J L run
  have h := (run.pooled_contacts hb he).trans cap
  have pos := Nat.mul_pos (pow_pos hb 3) ((Nat.mul_pos (pow_pos hb 2) he).trans_le hz)
  have := Nat.le_of_mul_le_mul_right h (pow_pos pos 2)
  omega

/-- Volume alone can certify all completed sweeps for a sufficiently large
scoring scale. This bound uses no cluster-overlap degree. -/
theorem contacts_of_scale (I : Initial G H a b D E K F Q₀ Z)
    (hb : 0 < b) (he : 0 < E) (hz : b^2*E ≤ Z)
    (balance : 8*Fintype.card V ≤ b^7*E^3)
    (room : 4^a*b^5*E^4 ≤ Q₀*Z^2) : PrefixBudget (I.padded hz) := by
  apply contacts_of_rooms hb he hz
  have each (c) (hc : c ∈ I.C) :
      4^a*(I.room c)^2 ≤ (I.region c).card * (E^2*(b^3*Z)^2) := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 64)
    calc
      _ = 4^a*(8*I.room c)^2 := by ring
      _ ≤ 4^a*(b^7*E^3)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        ((Nat.mul_le_mul_left 8 (Nat.sub_le _ _)).trans balance) _)
      _ = b^3*(4^a*b^5*E^4)*(E^2*b^6) := by ring
      _ ≤ b^3*(Q₀*Z^2)*(E^2*b^6) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ room)
      _ = b^3*Q₀*(E^2*(b^3*Z)^2) := by ring
      _ ≤ 64*(I.region c).card*(E^2*(b^3*Z)^2) :=
        Nat.mul_le_mul_right _ (I.volume c hc)
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4^a by positivity)
  rw [mul_sum]
  apply (sum_le_sum each).trans
  rw [← sum_mul]
  apply (Nat.mul_le_mul_right _ I.mass).trans
  rw [show 4^a*Fintype.card V*(E^2*(b^3*Z)^2) =
    4^a*(Fintype.card V*E^2*(b^3*Z)^2) by ring]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))

end Better.Balls
