import Intervals.Packet
import Intervals.Search

noncomputable section
namespace PolynomialVFT.Interval
open Range52 Finset
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] {q p d A B : ℕ}

/-- The modulus is computed once. The stored descriptors are (p,i,d), i < p. -/
def Generated (rank : V ≃ Fin (Fintype.card V)) (q p d : ℕ) :=
  ∃ h : Fin p → V → ZMod q, Function.Injective h ∧
    (∀ x y, x ≠ y → count (fun i => h i x = h i y) ≤ 2*d) ∧
    (∀ i y, q*count (fun x => h i x = y) ≤ 6*Fintype.card V) ∧
    ∀ i x, Range52.run p i.val d (rank x).val = ((h i x).val,5*d+9)

theorem generated (rank : V ≃ Fin (Fintype.card V)) (hq : 2^71 ≤ q)
    (hn : q < Fintype.card V) (hd : 1 ≤ d) (hp : p = (probe (2*q)).1)
    (hvol : Fintype.card V ≤ p^d*(p/2)) : Generated rank q p d := by
  have hv := choose_prime hq
  rw [← hp] at hv
  obtain ⟨hpr,hl,hu,_⟩ := hv
  have : Fact p.Prime := ⟨hpr⟩
  obtain ⟨j,hj⟩ := Nat.Prime.odd_of_ne_two hpr (by omega)
  have hs : 2*q ≤ 3*(p/2) := by omega
  let h := hashes (n := Fintype.card V) (p := p) q (p/2) d
  let e : Fin p → ZMod p := fun i => ↑i.val
  have he : Function.Injective e := by
    intro i k hik
    have := congrArg ZMod.val hik
    simpa [e,ZMod.val_natCast_of_lt i.isLt,ZMod.val_natCast_of_lt k.isLt,Fin.ext_iff] using this
  refine ⟨fun i => h (e i) ∘ rank,?_,?_,?_,?_⟩
  · intro a b hab
    apply he
    apply Range52.unique (s := p/2) (n := Fintype.card V) (p := p) (q := q)
      (by omega) hu (by omega) hd (by omega)
    funext z
    simpa [h] using congrFun hab (rank.symm z)
  · intro x y hxy
    refine le_trans ?_ (Range52.collision (p := p) (by omega) (by omega) hu hvol
        _ _ (rank.injective.ne hxy))
    rw [count_def,count_def]
    apply card_le_card_of_injOn e
    · exact fun _ hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
    · exact he.injOn
  · intro a y
    have hb : count (fun x => (h (e a) ∘ rank) x = y) ≤ count (fun z => h (e a) z = y) := by
      rw [count_def,count_def]
      apply card_le_card_of_injOn rank
      · exact fun _ hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
      · exact rank.injective.injOn
    refine (Nat.mul_le_mul_left q (hb.trans
      (Range52.fiber (p := p) (by omega) (by omega) hu d (e a) y))).trans ?_
    nlinarith only [Nat.mul_le_mul_right (Fintype.card V/(p/2)) hs,
      Nat.mul_div_le (Fintype.card V) (p/2),hn]
  · intro i x
    have hw := realized hu (e i) (rank x) d
    rw [show (e i).val = i.val from ZMod.val_natCast_of_lt i.isLt] at hw
    exact hw

theorem large (rank : V ≃ Fin (Fintype.card V)) (hq : 2^71 ≤ q)
    (hn : q < Fintype.card V) (hd : 1 ≤ d) (hp : p = (probe (2*q)).1)
    (hvol : Fintype.card V ≤ p^d*(p/2)) (hl : d ≤ depth V)
    (he : B*(q*(2*d)) ≤ A*p) : Family rank q A B (568*q) := by
  obtain ⟨H,hi,hc,hb,hr⟩ := generated rank hq hn hd hp hvol
  have hv := choose_prime hq
  rw [← hp] at hv
  refine ⟨Fin p,_,H,by rw [Fintype.card_fin]; omega,by rw [Fintype.card_fin]; omega,
    hi,?_,hb,fun i => Or.inl (Or.inr ⟨p,i.val,d,hv.2.2.1,i.isLt,hl,hr i⟩)⟩
  intro x y hxy
  rw [Fintype.card_fin]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hc x y hxy))).trans he

end PolynomialVFT.Interval
