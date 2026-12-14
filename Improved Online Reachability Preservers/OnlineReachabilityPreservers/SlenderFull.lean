import OnlineReachabilityPreservers.SlenderBudget

/-! The two support parameters are measured on the original input.
Full exclusion needs no degree test. The benchmark is the given
full input, not the printed half maximum. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Slender
open Finset Detour OrderedExpansion AllCrossings
open HalfCrossing (block marked mem_marked)
local notation "Before" => SourceAudit.BeforeIn
variable {n p h W D L : ℕ} {src kept : Fin p → List (Fin n)}

theorem full_start (rows : Fin p → List (Fin n))
    (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) (h+5))
    (large : 2 ≤ h) (hn : 0 < n) (hp : 0 < p)
    (r : Fits n p h (∑ i, (rows i).length)
      (eligible rows (4*(∑ i, (rows i).length)/p)).card
      (slots rows (4*(∑ i, (rows i).length)/p))) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) (h+5) ∧
      M ≤ 64*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  intro M
  let W := 4*M/n
  let copies := splitListVertices rows W
  have tall := r.tall (by omega)
  have pos : 0 < W := Nat.div_pos (by omega) hn
  have raw := (regularization_list_counts rows ss (D := W) pos Nat.one_pos).1
  rw [Fintype.card_fin] at raw
  change Fintype.card (ListVertexBlockIndex rows W) ≤ n + M/W at raw
  have b : 31*(M/W) ≤ 8*n := Splice.room hn (by omega)
  have ok : BridgeFree (Before copies) (h+5) :=
    free.split_list_vertices_any (fun v => v.fst)
      (fun {i x y} step => splitListVertices_step (width := W) (ss i) step)
  have nd i : (copies i).Nodup := splitListVertices_simple rows W i (ss i)
  have mass : (∑ i, (copies i).length) = M := sum_congr rfl fun i _ => splitListVertices_length rows W i
  have degree (v : ListVertexBlockIndex rows W) :
      (occurrences (fun i => (copies i).toFinset) v).card ≤ W := by
    simp only [copies, splitListVertices_toFinset]
    exact splitVertices_degree _ pos _
  exact Slender.budget false copies nd large ok hn hp
    (show 31*Fintype.card (ListVertexBlockIndex rows W) ≤ 39*n by omega) degree
    mass.le (by omega) r (eligible_mono (fun i => (splitListVertices_length rows W i).le) _)
    (slots_mono (fun i => (splitListVertices_length rows W i).le) _)

theorem literal_full_start (rows : Fin p → List (Fin n))
    (distinct : Function.Injective rows) (ne : ∀ i, rows i ≠ [])
    (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) (h+5))
    (large : 2 ≤ h) (hn : 0 < n) (hp : 0 < p)
    (r : Fits n p h (∑ i, (rows i).length)
      (eligible rows (4*(∑ i, (rows i).length)/p)).card
      (slots rows (4*(∑ i, (rows i).length)/p))) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) (h+5) ∧
      M ≤ 64*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  have tall := r.tall (by omega)
  exact regularization_list_frozen_distinct_of_indexed (half := false) (k := h+5)
    rows distinct ne ss free (by omega) hn hp (by omega) (by decide)
    (fun _ => full_start rows ss free large hn hp r)

end OnlineReachabilityPreservers.Slender
