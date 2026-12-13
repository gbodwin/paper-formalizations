import OnlineReachabilityPreservers.JointStripes

/-! Delete both heavy parts. Their complement has controlled projection
sizes and keeps a fixed share for every fixed gain above linear. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Joint
open Finset
variable {E A : Type*} [DecidableEq A] {S : Finset E} {f : E → A}
variable {n p N P k B r C : ℕ} {half : Bool}

theorem tail (S : Finset E) (f : E → A) (C : ℕ) (pos : 0 < S.card) :
    ∃ R ⊆ S, C*(R.image f).card ≤ (S.image f).card ∧
      ∀ x ∈ S, x ∉ R → (S.image f).card * projectionFiberCard S f (f x) ≤ C*S.card := by
  classical
  let N := (S.image f).card
  let R := S.filter fun x => C*S.card < N * projectionFiberCard S f (f x)
  refine ⟨R,filter_subset _ _,?_,fun _ on off => le_of_not_gt fun h => off (mem_filter.mpr ⟨on,h⟩)⟩
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ = ∑ _y ∈ R.image f, C*S.card := by rw [sum_const,smul_eq_mul]; ring
    _ ≤ ∑ y ∈ R.image f, N * projectionFiberCard S f y := by
      apply sum_le_sum
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp hx).2.le
    _ ≤ N*S.card := by
      rw [← mul_sum]
      unfold projectionFiberCard
      rw [sum_card_fiberwise_eq_card_filter]
      exact Nat.mul_le_mul_left _ (card_le_card (filter_subset _ _))

theorem band {R T : Finset E} (inside : T ⊆ S) (mass : S.card ≤ (r+1)*T.card)
    (apart : ∀ x ∈ T, x ∉ R)
    (limit : ∀ x ∈ S, x ∉ R → (S.image f).card * projectionFiberCard S f (f x) ≤ C*S.card) :
    BandLimit T f (16*C*(r+1)) := by
  right
  intro y
  by_cases hit : (T.filter fun x => f x=y).Nonempty
  · obtain ⟨x,h⟩ := hit
    obtain ⟨on,rfl⟩ := mem_filter.mp h
    rw [mul_assoc 16, mul_assoc 16, mul_assoc C]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul (card_le_card (image_mono f inside))
      (card_le_card (filter_subset_filter _ inside))).trans
      ((limit _ (inside on) (apart _ on)).trans (Nat.mul_le_mul_left _ mass)))
  · simp [projectionFiberCard,not_nonempty_iff_eq_empty.mp hit]

theorem remainder (paths : Fin P → List (Fin N))
    (simple : ∀ i, (paths i).Nodup) (ok : localOrderAdmissible half k paths)
    (pc : 0 < C) (nu : N ≤ C*n) (pu : P ≤ C*p)
    (top : ∀ other : Fin p → List (Fin n), (∀ i, (other i).Nodup) →
      localOrderAdmissible half k other → (∑ i, (other i).length) ≤ B)
    (pos : 0 < ∑ i, (paths i).length)
    (gain : (r+2)*C*B ≤ r*∑ i, (paths i).length) :
    let S := pieceIncidences paths univ
    ∃ T ⊆ S, S.card ≤ (r+1)*T.card ∧
      BandLimit T Prod.fst (16*((r+2)*C)*(r+1)) ∧
      BandLimit T Prod.snd (16*((r+2)*C)*(r+1)) := by
  intro S
  rw [← pieceIncidences_card simple univ] at pos gain
  change (r+2)*C*B ≤ r*S.card at gain
  obtain ⟨R,rs,rc,rt⟩ := tail S Prod.fst ((r+2)*C) pos
  obtain ⟨V,vs,vc,vt⟩ := tail S Prod.snd ((r+2)*C) pos
  have joint := (stripes paths simple ok pc nu pu top R V rs vs
    (rc.trans (by simpa using card_le_univ (S.image Prod.fst)))
    (vc.trans (by simpa using card_le_univ (S.image Prod.snd)))).trans gain
  let T := S \ (R ∪ V)
  have inside : T ⊆ S := sdiff_subset
  have mass : S.card ≤ (r+1)*T.card := by
    have eq : T.card+(R ∪ V).card = S.card := card_sdiff_add_card_eq_card (union_subset rs vs)
    have h := congrArg ((r+1) * ·) eq
    rw [mul_add,add_mul r 1 S.card,one_mul] at h
    omega
  exact ⟨T,inside,mass,band inside mass (fun _ h s => (mem_sdiff.mp h).2 (mem_union_left _ s)) rt,
    band inside mass (fun _ h s => (mem_sdiff.mp h).2 (mem_union_right _ s)) vt⟩

end OnlineReachabilityPreservers.Joint
