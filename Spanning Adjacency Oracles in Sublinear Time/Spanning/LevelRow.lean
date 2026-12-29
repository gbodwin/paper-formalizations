import Spanning.LevelPrefix

namespace Spanning.Levels
open Finset
variable {n B : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem row_card (I : Input n) (v : Vertex n) : (degreeRow I v).card = I.degree v :=
  List.toFinset_card_of_nodup (I.unique v)

theorem block_bound (I : Input n) (v : Vertex n) (bp : 0 < B) :
    I.degree v ≤ blocks I B v * B := by
  have e : I.degree v - 1 < ((I.degree v-1)/B+1)*B :=
    (Nat.div_lt_iff_lt_mul bp).mp (Nat.lt_succ_self _)
  unfold blocks
  omega

theorem row_miss (I : Input n) (v : Vertex n) (j : ℕ) (bp : 0 < B)
    {S : Finset (Vertex n)} (sub : S ⊆ degreeRow I v) (big : B ≤ S.card) :
    (Law.uniform K (family I B j v) (draw_live ..)).prob (fun r => Disjoint r S)
      ≤ 1/(2:K)^j := by
  have l := card_pos.mp (bp.trans_le big)
  have le : (degreeRow I v \ S).card ≤ blocks I B v*S.card := by
    apply (card_le_card sdiff_subset).trans
    rw [row_card]
    exact (block_bound I v bp).trans (Nat.mul_le_mul_left _ big)
  have q := draw_miss sub l (show 0 < blocks I B v by exact Nat.succ_pos _) le j
  have pos : (0:K) < (family I B j v).card := by
    exact_mod_cast card_pos.mpr (show (family I B j v).Nonempty from draw_live ..)
  unfold family at pos ⊢
  rw [Law.uniform_prob _ _ (fun r => Disjoint r S),div_le_div_iff₀ pos (by positivity),one_mul,mul_comm]
  exact_mod_cast q

theorem row_sub {I : Input n} {p : Schedule I} (t : ℕ) (v c : Vertex n) :
    adjacent p t v c ⊆ degreeRow I v := by
  intro w h
  exact List.mem_toFinset.mpr ((I.exactList v w).mpr (mem_filter.mp h).2)

theorem pool_sub {I : Input n} {p : Schedule I} (t : ℕ) (v : Vertex n) :
    pool p t v ⊆ degreeRow I v := filter_subset ..

end Spanning.Levels
