import OnlineReachabilityPreservers.StraitGrowth

/-! A short route between large incidence sets after arbitrary label exclusions. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Separator
open Finset
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p k C B m j : ℕ} {rows : Family n p} {S T : Finset (Fin p × Fin n)}
  {X : Finset (Fin n)} {I : Finset (Fin p)}

def spanLength (M j : ℕ) := j * (2*divisor M)

theorem Minimum.spread_large (h : Minimum n p k C (mass rows) B)
    (ss : ∀ i, (rows i).Nodup) (legal : HalfBridgeFree (Before rows) k)
    (sub : S ⊆ pieceIncidences rows univ) (start : m ≤ S.card)
    (large : mass rows < 2^(j+1)*(m-charge (mass rows) X I)) :
    mass rows < 2*(spread (pieceIncidences rows univ) S X I (spanLength (mass rows) j)).card := by
  have inc := spread_le (pieceIncidences rows univ) S X I
  apply after_charge (fun _ _ le => card_le_card (inc le)) (by unfold divisor; positivity)
    (h.spread_step ss legal S X I)
  exact large.trans_le (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
    (start.trans (card_le_card (spread_base sub))) _))

theorem Minimum.connect (h : Minimum n p k C (mass rows) B)
    (ss : ∀ i, (rows i).Nodup) (legal : HalfBridgeFree (Before rows) k)
    (sl : S ⊆ pieceIncidences rows univ) (tr : T ⊆ pieceIncidences rows univ)
    (left : m ≤ S.card) (right : m ≤ T.card)
    (large : mass rows < 2^(j+1)*(m-charge (mass rows) X I)) :
    let d := spanLength (mass rows) j
    ∃ x ∈ S, ∃ y ∈ T, Avoid (pieceIncidences rows univ) X I (d+d) x y := by
  intro d
  let E := pieceIncidences rows univ
  let U := spread E S X I d
  let V := spread E T X I d
  have meet : ¬ Disjoint U V := by
    intro diff
    have cap : U ∪ V ⊆ E := union_subset (filter_subset _ _) (filter_subset _ _)
    have le : U.card + V.card ≤ mass rows := (card_union_of_disjoint diff).ge.trans
      ((card_le_card cap).trans_eq (pieceIncidences_card ss univ))
    have l : mass rows < 2*U.card := h.spread_large ss legal sl left large
    have r : mass rows < 2*V.card := h.spread_large ss legal tr right large
    omega
  obtain ⟨z,zu,zv⟩ := not_disjoint_iff.mp meet
  obtain ⟨_,x,hx,a⟩ := mem_filter.mp zu
  obtain ⟨_,y,hy,b⟩ := mem_filter.mp zv
  exact ⟨x,hx,y,hy,a.join b.back⟩

end OnlineReachabilityPreservers.Comparison.Separator
