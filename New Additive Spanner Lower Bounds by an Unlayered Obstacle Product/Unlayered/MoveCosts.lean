import Unlayered.LocalMoves
namespace Unlayered.Product.Config
open Grid SimpleGraph
noncomputable section
variable (C : Config) (a : C.Demand)

def Same (b : C.Demand) := (C.label a).2 = (C.label b).2

structure MoveCosts (gap : ℕ) where
  sep : C.Separation a gap
  φ : C.I → ℝ
  span : ∀ s t, Start C.ri s → Start C.ri t → 2*(φ t-φ s) ≤ gap
  still : ∀ s t, Start C.ri t → ∀ p : C.innerGraph.Walk s t, φ t-φ s ≤ p.length
  same : ∀ b, C.Same a b → ∀ s, ∀ p : C.innerGraph.Walk s (C.output b),
    φ (C.input b) - φ s ≤ p.length - (len C.hi (C.label a) : ℝ)
  diff : ∀ b, ¬ C.Same a b → ∀ s, Start C.ri s → ∀ p : C.innerGraph.Walk s (C.output b),
    (gap : ℝ) ≤ p.length + ((C.m : ℝ)+1) - C.gain a sep.outer b
  back : ∀ b, ∀ k : ℕ, (gap : ℝ) ≤ k + ((C.m : ℝ)+1) - (-C.gain a sep.outer b)
  zig : ∀ b c, ∀ k : ℕ, (gap : ℝ) ≤ ((C.m : ℝ)+1) + (k+((C.m : ℝ)+1)) -
    (C.gain a sep.outer c - C.gain a sep.outer b)
end
end Unlayered.Product.Config

namespace Unlayered.Round.Setup
open Unlayered.Pairwise Grid Product
noncomputable section
variable {P : Param} (R : Setup P) {n : ℕ} (hn : 4*R.ro ≤ n)

theorem gain_eq (a b : (R.config hn).Demand) :
    (R.config hn).gain a (R.separation hn a).outer b =
      R.advance ((R.config hn).label a) ((R.config hn).label b) := by
  unfold Config.gain
  change (R.config hn).fee a * (R.normal a.2).score b.2.val = _
  erw [R.price hn,R.quote]
  rfl

def costs (a : (R.config hn).Demand) : (R.config hn).MoveCosts a R.d where
  sep := R.separation hn a
  φ := potential ((R.config hn).label a)
  span := by
    intro s t hs ht
    linarith only [(R.pot_bounds ((R.config hn).label a) s hs).1,
      (R.pot_bounds ((R.config hn).label a) t ht).2]
  still := fun _ _ ht p => lemma14 ((R.config hn).label a) ht p
  same := fun b h _ p => same_cost (a := (R.config hn).label a) (b := (R.config hn).label b) h p
  diff := by
    intro b h s hs p
    rw [R.z hn,R.gain_eq hn]
    exact R.lemma13 (a := (R.config hn).label a) (b := (R.config hn).label b) h hs p
  back := by
    intro b k
    rw [R.z hn,R.gain_eq hn]
    have hl : R.d ≤ P.L := R.tolerance.trans
      ((Nat.le_mul_of_pos_left _ (by have := P.cp;positivity : 0 < 1073741824*P.c^2)).trans
        (Nat.le_mul_of_pos_left _ P.cp))
    exact (Nat.cast_le.mpr hl).trans (R.lemma11 _ _ k)
  zig := by
    intro b c k
    rw [R.z hn,R.gain_eq hn,R.gain_eq hn]
    exact (show (R.d : ℝ) ≤ 4*P.m by linarith [R.small,Nat.cast_nonneg (α := ℝ) R.d]).trans
      (R.lemma12 _ _ _ k)

end
end Unlayered.Round.Setup
