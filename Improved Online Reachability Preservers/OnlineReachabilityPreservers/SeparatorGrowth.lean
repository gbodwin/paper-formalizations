import OnlineReachabilityPreservers.SeparatorBall

/-! Until a ball occupies more than half the incidences, its next
layer gains at least a fixed inverse-square logarithmic fraction. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Separator
open Finset
variable {n p d k C M a b : ℕ} {rows : Family n p}

theorem divisor_mono : Monotone divisor := by
  intro a b ab
  exact Nat.mul_le_mul (Nat.add_le_add_right (Nat.log_mono_right ab) 1)
    (Nat.add_le_add_right (Nat.log_mono_right ab) 2)

theorem gain_lt (le : a ≤ M) (h : gain a < 2*(b : ℚ)) :
    a < 2*divisor M*b := by
  have pos : 0 < (divisor a : ℚ) := by unfold divisor; positivity
  have u : (a : ℚ) < 2*divisor a*b := by
    rw [gain,div_lt_iff₀ pos] at h
    linarith
  have lt : a < 2*divisor a*b := by exact_mod_cast u
  exact lt.trans_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (divisor_mono le)))

theorem ExpansionAt.growth (h : ExpansionAt C rows) (ss : ∀ i, (rows i).Nodup)
    {x : Fin p × Fin n} (on : x ∈ pieceIncidences rows univ)
    (small : 2*(ball (pieceIncidences rows univ) x (d+1)).card ≤ mass rows) :
    let A := fun i => (ball (pieceIncidences rows univ) x i).card
    A d < 2*divisor (mass rows)*(A (d+1)-A d) := by
  let E := pieceIncidences rows univ
  let S := ball E x d
  let T := ball E x (d+1)
  let X := S.image Prod.snd
  let I := S.image Prod.fst
  let U := inside rows X I
  let V := inside rows Xᶜ Iᶜ
  let F := crossing rows X I
  have xs : x ∈ S := mem_ball.mpr ((Walk.stay on).extend (Nat.zero_le _))
  have inc : S ⊆ U := fun e hit =>
    mem_filter.mpr ⟨(mem_ball.mp hit).ends,mem_image_of_mem _ hit,mem_image_of_mem _ hit⟩
  have span : U ∪ F ⊆ T := by
    intro e he
    rcases mem_union.mp he with l|r
    · exact ball_step (mem_filter.mp l).1 (.inl (mem_filter.mp l).2.1)
    obtain ⟨mem,apart⟩ := mem_filter.mp r
    apply ball_step mem
    change e.2 ∈ X ∨ e.1 ∈ I
    tauto
  have dis : Disjoint U F := by
    apply disjoint_left.mpr
    intro e l r
    obtain ⟨_,v,i⟩ := mem_filter.mp l
    exact (mem_filter.mp r).2 (iff_of_true v i)
  have pay : U.card + F.card ≤ T.card := (card_union_of_disjoint dis).ge.trans (card_le_card span)
  have total : U.card + V.card + F.card = mass rows := count ss X I
  have start : 0 < S.card := card_pos.mpr ⟨_,xs⟩
  have keep := card_le_card inc
  change 2*T.card ≤ mass rows at small
  have left : 0 < X.card + I.card :=
    Nat.add_pos_left (card_pos.mpr ⟨_,mem_image_of_mem _ xs⟩) _
  have pos : 0 < V.card := by omega
  obtain ⟨e,hit⟩ := card_pos.mp pos
  have missed := card_pos.mpr (show Xᶜ.Nonempty from ⟨e.2,(mem_filter.mp hit).2.1⟩)
  have xv : X.card + Xᶜ.card = n := by simp
  have ip : I.card + Iᶜ.card = p := by simp
  have cut := h X I left (by omega)
  have gap : gain (min U.card V.card) < 2*(F.card : ℚ) :=
    lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg (by positivity) (gain_nonneg _))) cut
  rw [min_eq_left (show U.card ≤ V.card by omega)] at gap
  have res := gain_lt (show U.card ≤ mass rows by omega) gap
  exact lt_of_le_of_lt keep (res.trans_le (Nat.mul_le_mul_left _ (show F.card ≤ T.card-S.card by omega)))

end OnlineReachabilityPreservers.Comparison.Separator
