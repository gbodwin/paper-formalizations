import InitInner
namespace Better.Balls
open Finset
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {v : V} {b e K r s m t : ℕ}

/-- An actual induced-ball solution for every ordered pair on the selected layer. -/
def Boundary (G : SimpleGraph V) (v : V) (s e K : ℕ) : Prop :=
  let S := ball G v s
  let W := G.induce (S : Set V)
  ∃ J : SimpleGraph ↥S, J ≤ W ∧ J.edgeSet.ncard ≤ K*e*S.card ∧
    ∀ x y : ↥S, x.val ∈ layer G v s → y.val ∈ layer G v s → J.edist x y = W.edist x y

def GuardChoice (G : SimpleGraph V) (v : V) (r e K : ℕ) : Prop :=
  ∃ s, r < s ∧ s ≤ 2*r ∧ (layer G v s).card^4 ≤ (ball G v s).card*e^3 ∧ Boundary G v s e K

theorem guard_le (b e : ℕ) : guardScale b e ≤ b*e := by
  unfold guardScale
  split
  · exact Nat.mul_le_mul_left _ (Nat.sqrt_le_self _)
  exact le_rfl

theorem guard_thin {Q : ℕ} (hb : 0 < b) (h : Q ≤ b*e)
    (small : m ≤ b^3*Q) (thin : t^2*b^3 ≤ m*Q) : t^4 ≤ m*e^3 := by
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hb 6)
  calc
    _ = (t^2*b^3)^2 := by ring
    _ ≤ (m*Q)^2 := Nat.pow_le_pow_left thin _
    _ = m*m*Q^2 := by ring
    _ ≤ m*(b^3*Q)*Q^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ small)
    _ = m*b^3*Q^3 := by ring
    _ ≤ m*b^3*(b*e)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
    _ = _ := by ring

theorem boundary_cheap (hb : 0 < b) (hk : 72 ≤ K)
    (small : (ball G v s).card ≤ b^3*guardScale b e)
    (thin : (layer G v s).card^2*b^3 ≤ (ball G v s).card*guardScale b e) :
    Boundary G v s e K := by
  classical
  let S := ball G v s
  let Q := guardScale b e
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
  obtain ⟨J,sub,jp,jc⟩ := guard_budget (e := e) hb (W := ↥S) (G.induce (S : Set V))
    (A ×ˢ A) cap limit (lin.trans (Nat.mul_le_mul_right _ (by omega)))
  rw [Fintype.card_coe] at jc
  refine ⟨J,sub,jc.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk)),?_⟩
  intro x y hx hy
  exact jp (x,y) (mem_product.mpr ⟨mem_filter.mpr ⟨mem_attach _ _,hx⟩,
    mem_filter.mpr ⟨mem_attach _ _,hy⟩⟩)

theorem guard_choice (hb : 0 < b) (hk : 72 ≤ K) (rad : b^3 ≤ r)
    (small : ¬ b^3*guardScale b e ≤ 64*(ball G v (2*r)).card) : GuardChoice G v r e K := by
  obtain ⟨s,rs,sr,thin⟩ := (scaled_layer G v r b (guardScale b e) hb).resolve_left
    (fun h => small (scale_volume hb rad h))
  have h : (ball G v s).card ≤ b^3*guardScale b e := by
    have m := card_le_card (ball_mono (G := G) (x := v) sr)
    omega
  exact ⟨s,rs,sr,guard_thin hb (guard_le b e) h thin,boundary_cheap hb hk h thin⟩

/-- Large in the integer normalization of Lemma 14. -/
def PrintedLarge (r e m : ℕ) := r^4*e^3 ≤ 16^4*m^3

theorem printed_volume (rad : b^3 ≤ r) (big : PrintedLarge r e m) : b^3*(b*e) ≤ 64*m := by
  apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
  calc
    _ = (b^3)^4*e^3 := by ring
    _ ≤ r^4*e^3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left rad 4)
    _ ≤ 16^4*m^3 := big
    _ ≤ (64*m)^3 := by rw [mul_pow]; exact Nat.mul_le_mul_right _ (by decide)

/-- Only the annulus between the two volume tests needs extra information
for this proof of the literal Lemma 14 classification. -/
def MiddleGuards (G : SimpleGraph V) (b e D K : ℕ) : Prop :=
  ∀ v r, b^3 ≤ r → r ≤ 2*(b^3*D) →
    b^3*guardScale b e ≤ 64*(ball G v (2*r)).card →
    ¬ PrintedLarge r e (ball G v (2*r)).card → GuardChoice G v r e K

end Better.Balls
