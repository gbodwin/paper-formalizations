import Spanning.LevelAmount

namespace Spanning.Levels
open Finset
variable {n k : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [FloorSemiring K] {ρ : K}

def rowLaw (I : Input n) (ρ : K) (j : ℕ) (v : Vertex n) :=
  Law.uniform K (draw (degreeRow I v) (amount I ρ j v)) (draw_live ..)

def paper (b : Bias K) (I : Input n) (k : ℕ) (ρ : K) (j : ℕ) :=
  (markLaw b n k).pair ((Law.independent (rowLaw I ρ j)).iid (Fin (k+1)))

theorem exact_miss (I : Input n) (v : Vertex n) (j : ℕ) (hp : 1 ≤ ρ)
    {S : Finset (Vertex n)} (sub : S ⊆ degreeRow I v) (big : ⌈ρ⌉₊ ≤ S.card) :
    (rowLaw I ρ j v).prob (fun r => Disjoint r S) ≤ 1/(2:K)^j := by
  have bp := Nat.ceil_pos.mpr (zero_lt_one.trans_le hp)
  have l := card_pos.mp (bp.trans_le big)
  have le : (degreeRow I v \ S).card ≤ blocks I ⌈ρ⌉₊ v*S.card := by
    apply (card_le_card sdiff_subset).trans
    rw [row_card]
    exact (block_bound I v bp).trans (Nat.mul_le_mul_left _ big)
  have a := big.trans ((card_le_card sub).trans (row_card I v).le)
  have q := long_draw sub l (show 0 < blocks I ⌈ρ⌉₊ v by exact Nat.succ_pos _) le
    (amount_lower I hp j v a)
  have pos : (0:K) < (draw (degreeRow I v) (amount I ρ j v)).card := by
    exact_mod_cast card_pos.mpr (draw_live (degreeRow I v) (amount I ρ j v))
  rw [rowLaw,Law.uniform_prob _ _ (fun r => Disjoint r S),div_le_div_iff₀ pos (by positivity),
    one_mul,mul_comm]
  exact_mod_cast q

theorem paper_miss (b : Bias K) (I : Input n) (hp : 1 ≤ ρ) (j : ℕ)
    (t : Fin (k+1)) (v : Vertex n) (S : Schedule I → Finset (Vertex n))
    (sub : ∀ p, S p ⊆ degreeRow I v)
    (stable : ∀ (x : Marks n k) (y : Rows n k) z,
      S (plan I (x,Function.update y t z)) = S (plan I (x,y))) :
    (paper b I k ρ j).prob (miss I ⌈ρ⌉₊ t v S) ≤ 1/(2:K)^j := by
  apply Law.right_bound
  intro x
  apply Law.conditional (fun _ : Fin (k+1) => Law.independent (rowLaw I ρ j)) t
  intro y
  apply Law.conditional (rowLaw I ρ j) v
  intro z
  by_cases q : ⌈ρ⌉₊ ≤ (S (plan I (x,y))).card
  · apply le_trans _ (exact_miss I v j hp (sub _) q)
    apply Law.prob_mono
    intro r e
    apply disjoint_left.mpr
    intro w hr hs
    apply e.2
    refine ⟨w,?_,?_⟩
    · rw [sample_at]
      exact ⟨List.mem_toFinset.mp (sub _ hs),by simpa only [Function.update_self] using hr⟩
    · rwa [stable x y]
  · rw [impossible]
    · exact div_nonneg zero_le_one (by positivity)
    intro r e
    exact q (by simpa only [stable x y] using e.1)

end Spanning.Levels
