import Spanning.Marginal
import Mathlib.Data.Fintype.Prod

namespace Spanning
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {G : Graph V}

def HeavyHit (G : Graph V) (c : V → V) (D r : ℕ) (w : V → Finset V) :=
  ∀ v a, D ≤ r*(fiber G c v a).card → ¬ Disjoint (w v) (fiber G c v a)

open Classical in
noncomputable def failures (G : Graph V) (c : V → V) (D r k : ℕ) :=
  (pool G k).filter fun w => ¬ HeavyHit G c D r w

theorem hit_all (c : V → V) {D C r : ℕ} (dp : 0 < D) (cp : 0 < C) (rp : 0 < r)
    (upper : ∀ v, (nb G v).card ≤ C*D) (j : ℕ) :
    2^j * (failures G c D r (C*r*j)).card ≤
      (Fintype.card V)^2 * (pool G (C*r*j)).card := by
  classical
  let I := (univ : Finset (V × V)).filter fun p => D ≤ r*(fiber G c p.1 p.2).card
  let events := fun p : V × V => missed G c (C*r*j) p.1 p.2
  have h : failures G c D r (C*r*j) ⊆ I.biUnion events := by
    intro w hw
    obtain ⟨hw,no⟩ := mem_filter.mp hw
    unfold HeavyHit at no
    push Not at no
    obtain ⟨v,a,b,d⟩ := no
    exact mem_biUnion.mpr ⟨(v,a),mem_filter.mpr ⟨mem_univ _,b⟩,mem_filter.mpr ⟨hw,d⟩⟩
  have per : ∀ p ∈ I, 2^j * (events p).card ≤ (pool G (C*r*j)).card := by
    intro p hp
    have b := (mem_filter.mp hp).2
    have live : (fiber G c p.1 p.2).Nonempty := by
      apply card_pos.mp
      by_contra! z
      rw [Nat.eq_zero_of_le_zero z,mul_zero] at b
      omega
    apply pair_miss c _ _ (Nat.mul_pos cp rp) live _ j
    rw [Nat.mul_assoc]
    exact (upper _).trans (Nat.mul_le_mul_left _ b)
  have size : I.card ≤ (Fintype.card V)^2 := by
    simpa only [Fintype.card_prod,pow_two] using card_le_univ I
  exact (Nat.mul_le_mul_left _ (card_le_card h)).trans
    ((finite_union I events per).trans (Nat.mul_le_mul_right _ size))

end Spanning
