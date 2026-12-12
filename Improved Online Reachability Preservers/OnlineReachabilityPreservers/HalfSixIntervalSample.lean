import OnlineReachabilityPreservers.HalfSixIntervalBound
import OnlineReachabilityPreservers.HalfSixIntervalHit

/-! Eleventh-root dependence on the number of distinct interval unions per cell. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset IncidenceSample
local notation "Before" => SourceAudit.BeforeIn
theorem regularization_list_output_average_half_six_of_interval_count {n p r : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (hn : 0<n) (hp : 0<p)
    (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (pos : 0 < r)
    (few : let base := removeOppositeIntersections paths
           2*(intervalSets base).card ≤ r^11*(∑ i, (base i).length)) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤(768000*(4*(4*r)))*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ listOutputAverageCaps clean := by
  let base := removeOppositeIntersections paths
  have sub := removeOppositeIntersections_sublist paths
  have nd (i) : (base i).Nodup := (sub i).nodup (simple i)
  have lin : LinearRows base :=
    fun {_ _ _ _} ne => removeOppositeIntersections_unique simple free (by decide) ne
  obtain ⟨D,cost,hit⟩ := avoid (pieceIncidences base univ) (intervalSets base) pos (d := 11)
    (fun e he => (intervalSets_card lin e he).ge) (by rw [pieceIncidences_card nd]; exact few)
  let kept := erasePieceIncidences base D
  have keep := erasePieceIncidences_sublist base D
  have cut (i) : (kept i).Sublist (paths i) := (keep i).trans (sub i)
  have ok : HalfBridgeFree (Before kept) 6 := by
    intro k small b early
    exact free small (b.mapPaths id Function.injective_id
      (fun i _ _ step => listBefore_of_sublist (simple i) (cut i) step)) early
  have one : LinearRows kept := fun {_ _ _ _} ne a b c d =>
    lin ne ((keep _).subset a) ((keep _).subset b) ((keep _).subset c) ((keep _).subset d)
  refine interval_output kept (fun i => (cut i).nodup (simple i)) ok one
    (intervalSets_hit nd hit) hn hp dense long ?_ (sum_le_sum fun i _ => (cut i).length_le)
  rw [pieceIncidences_card nd] at cost
  have half : (∑ i, (paths i).length) ≤ 2*∑ i, (base i).length :=
    removeOppositeIntersections_mass simple free (by decide)
  have pay := congrArg (fun k => 4*r*k) (erasePieceIncidences_mass_add_loss nd univ D)
  dsimp only [kept] at *
  linarith only [cost,half,pay]

theorem regularization_literal_output_average_half_six_of_interval_count {n p r : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i≠[] ∧ (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length)
    (pos : 0 < r)
    (few : let base := removeOppositeIntersections paths
           2*(intervalSets base).card ≤ r^11*(∑ i, (base i).length)) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤(13824000*(4*(4*r)))*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ listOutputAverageCaps clean := by
  obtain ⟨v,vFit,q,qFit,rows,oneToOne,nonempty,simple,allowed,lower,upper,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention (half := true)
      (retention := 768000*(4*(4*r))) paths distinct (fun i => (valid i).1)
      (fun i => (valid i).2) free (by decide) hn hp dense
      (fun long => regularization_list_output_average_half_six_of_interval_count paths
        (fun i => (valid i).2) free hn hp dense long pos few)
  rw [← Nat.mul_assoc] at lower
  exact ⟨v,vFit,q,qFit,rows,oneToOne,fun i => ⟨nonempty i,simple i⟩,allowed,lower,upper,caps⟩

end OnlineReachabilityPreservers
