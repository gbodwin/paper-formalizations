import TouchRate
namespace Better.Balls
open Finset
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {v : V} {a b e q K r s m : ℕ}

def wideScale (a b e q : ℕ) := (4*2^a)*(b^2*e*q)

theorem choose_width (he : 0 < e) :
    ∃ q : ℕ, 0 < q ∧ q^3 ≤ e^2 ∧ e^2 ≤ 8*q^3 := by
  obtain ⟨q,hq,cube,dil⟩ := choose_dilation (pow_pos he 2) (by decide : 0 < 3)
  have top : e^2 < (q+1)^3 := lt_of_not_ge (fun le => Nat.not_succ_le_self q (dil _ le))
  exact ⟨q,hq,cube,top.le.trans ((Nat.pow_le_pow_left
    (show q+1 ≤ 2*q by omega) 3).trans (by rw [mul_pow]; exact le_rfl))⟩

theorem wide_room (a b : ℕ) (hq : 0 < q) (low : e^2 ≤ 8*q^3) :
    b^2*e ≤ wideScale a b e q ∧ 4^a*b^5*e^4 ≤ (b*q)*(wideScale a b e q)^2 := by
  unfold wideScale
  constructor
  · exact (Nat.le_mul_of_pos_right _ hq).trans (Nat.le_mul_of_pos_left _ (by positivity))
  · rw [show (4:ℕ)^a = (2^a)^2 by rw [← pow_mul,Nat.mul_comm,pow_mul]; rfl]
    have h : e^2 ≤ 16*q^3 := low.trans (Nat.mul_le_mul_right _ (by decide))
    convert Nat.mul_le_mul_left ((2^a)^2*b^5*e^2) h using 1 <;> ring

theorem wide_volume (low : e^2 ≤ 8*q^3) (vol : b^3*(b*q) ≤ 64*m) :
    b^12*e^2 ≤ 128^3*m^3 := by
  apply (Nat.mul_le_mul_left _ low).trans
  convert Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left vol 3) using 1 <;> ring

theorem wide_batch (hb : 0 < b) (cap : q^3 ≤ e^2) : Batch.{u} 72 e b (b*q) := by
  have bd : Batch.{u} 5 e b (b*q) := batch_ce hb (by rw [mul_pow]; exact Nat.mul_le_mul_left _ cap)
  intro W inst G P p h r
  obtain ⟨J,sub,dist,cost⟩ := bd G P p h r
  exact ⟨J,sub,dist,cost.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))⟩

theorem wide_boundary (hb : 0 < b) (width : q^3 ≤ e^2) (hk : 72 ≤ K)
    (small : (ball G v s).card ≤ b^3*(b*q))
    (thin : (layer G v s).card^2*b^3 ≤ (ball G v s).card*(b*q)) :
    Boundary G v s e K := by
  classical
  let S := ball G v s
  let Q := (b*q)
  let A := S.attach.filter (fun x => x.val ∈ layer G v s)
  have cnt : A.card ≤ (layer G v s).card :=
    card_le_card_of_injOn Subtype.val (fun _ h => (mem_filter.mp h).2)
      (fun _ _ _ _ h => Subtype.ext h)
  have lin : (A ×ˢ A).card*b^3 ≤ Fintype.card ↥S * Q := by
    rw [card_product,Fintype.card_coe,← sq]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left cnt 2)).trans thin
  have limit : (A ×ˢ A).card ≤ Q^2 := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hb 3)
    apply lin.trans
    rw [Fintype.card_coe]
    exact (Nat.mul_le_mul_right _ small).trans (by unfold Q; ring_nf; exact le_rfl)
  have cap : (A ×ˢ A).card^2*b^3 ≤ Fintype.card ↥S * Q^3 := by
    convert Nat.mul_le_mul lin limit using 1 <;> ring
  obtain ⟨J,sub,jp,jc⟩ := wide_batch hb width (W := ↥S) (G.induce (S : Set V))
    (A ×ˢ A) cap limit (lin.trans (Nat.mul_le_mul_right _ (by omega)))
  rw [Fintype.card_coe] at jc
  refine ⟨J,sub,jc.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk)),?_⟩
  intro x y hx hy
  exact jp (x,y) (mem_product.mpr ⟨mem_filter.mpr ⟨mem_attach _ _,hx⟩,
    mem_filter.mpr ⟨mem_attach _ _,hy⟩⟩)

theorem wide_choice (hb : 0 < b) (width : q^3 ≤ e^2) (hk : 72 ≤ K) (rad : b^3 ≤ r)
    (small : ¬ b^3*(b*q) ≤ 64*(ball G v (2*r)).card) : GuardChoice G v r e K := by
  obtain ⟨s,rs,sr,thin⟩ := (scaled_layer G v r b ((b*q)) hb).resolve_left
    (fun h => small (scale_volume hb rad h))
  have h : (ball G v s).card ≤ b^3*(b*q) := by
    have m := card_le_card (ball_mono (G := G) (x := v) sr)
    omega
  have le : q ≤ e := (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    (width.trans (Nat.pow_le_pow_right (show 0 < e by
      by_contra! bad
      rw [show e = 0 by omega] at width
      simp at width
      subst q
      simp at small) (by decide)))
  exact ⟨s,rs,sr,guard_thin hb (Nat.mul_le_mul_left _ le) h thin,wide_boundary hb width hk h thin⟩

end Better.Balls
