import OnlineReachabilityPreservers.SpliceFull
import OnlineReachabilityPreservers.SpliceFrozen

/-! Full exclusion survives vertex copies. This uses the full input mass,
without any comparison of the full and half extrema in Lemma 39. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Splice
open Finset
open Beacon (far)
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn
variable {n p M h : ℕ}

theorem regularization_list_frozen_full_fourth_power (rows : Fin p → List (Fin n))
    (ss : ∀ i, (rows i).Nodup) (large : 2 ≤ h) (hn : 0 < n) (hp : 0 < p)
    (dense : 100*n*(h+1) ≤ ∑ i, (rows i).length) (long : 100*p*h ≤ ∑ i, (rows i).length)
    (volume : 800 * (4*h)^4 * 200^3 * n^3 * p^2 ≤ (∑ i, (rows i).length)^4)
    (free : BridgeFree (Before rows) (h+5)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) (h+5) ∧
      M ≤ 12*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  intro M
  have tall := (Nat.le_mul_of_pos_right (100*n) (by omega : 0 < h+1)).trans dense
  have wide := (Nat.le_mul_of_pos_right (100*p) (by omega : 0 < h)).trans long
  let W := 4*M/n
  let copies := splitListVertices rows W
  apply regularization_list_frozen_after_quarter_width_deletions (half := false) (k := h+5)
    rows ss hn hp (by omega) (by omega)
  obtain ⟨pos,bound,_⟩ := four_average_width hn (show n ≤ M by omega)
  have raw := (regularization_list_counts rows ss (D := W) pos Nat.one_pos).1
  rw [Fintype.card_fin] at raw
  have room : Fintype.card (ListVertexBlockIndex rows W) ≤ 2*n := by
    change Fintype.card (ListVertexBlockIndex rows W) ≤ n + M/W at raw
    change 3*(M/W) ≤ n at bound
    omega
  have mass : (∑ i, (copies i).length) = M :=
    sum_congr rfl fun i _ => splitListVertices_length rows W i
  have safe : BridgeFree (Before copies) (h+5) :=
    free.split_list_vertices_any (·.fst) (fun {i _ _} => splitListVertices_step (ss i))
  have weaker : HalfBridgeFree (Before copies) (h+4) :=
    fun t small b _ => (safe (k := t) (by omega)).false b
  have simple (i) := splitListVertices_simple rows W i (ss i)
  obtain ⟨kept,sub,_,cert,paid⟩ := repair copies simple
    large weaker hn hp room mass.le dense long volume
  have ok : BridgeFree (Before kept) (h+5) :=
    cert.full simple (fun j => (sub j).trans List.filter_sublist)
      (fun {i j _} ne same l r =>
        splitListPaths_disjoint ne same ((sub i).subset l) ((sub j).subset r)) large safe
  rw [mass] at paid
  exact ⟨kept,sub,ok,show 3*M ≤ 4*(∑ i, (kept i).length) by omega⟩

theorem regularization_list_frozen_full_fourth_power_distinct (rows : Fin p → List (Fin n))
    (distinct : Function.Injective rows) (ne : ∀ i, rows i ≠ [])
    (ss : ∀ i, (rows i).Nodup) (large : 2 ≤ h) (hn : 0 < n) (hp : 0 < p)
    (dense : 100*n*(h+1) ≤ ∑ i, (rows i).length) (long : 100*p*h ≤ ∑ i, (rows i).length)
    (volume : 800 * (4*h)^4 * 200^3 * n^3 * p^2 ≤ (∑ i, (rows i).length)^4)
    (free : BridgeFree (Before rows) (h+5)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) (h+5) ∧
      M ≤ 12*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  have tall := (Nat.le_mul_of_pos_right (100*n) (by omega : 0 < h+1)).trans dense
  exact regularization_list_frozen_distinct_of_indexed (half := false) (k := h+5)
    rows distinct ne ss free (by omega) hn hp (by omega) (by decide)
    (fun _ => regularization_list_frozen_full_fourth_power rows ss large hn hp dense long volume free)

end OnlineReachabilityPreservers.Detour.Splice
