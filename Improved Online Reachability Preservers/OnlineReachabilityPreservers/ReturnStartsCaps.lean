import OnlineReachabilityPreservers.ReturnStartsBudget
import OnlineReachabilityPreservers.FrozenDegreeClipping

/-! Starting-average cleaning for either of two vertex tests.
The excess test only uses the original degrees. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.AllCrossings
open Finset Detour
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn
variable {n p h : ℕ}

def Test (rows : Fin p → List (Fin n)) (h : ℕ) : Prop :=
  let M := ∑ i, (rows i).length
  10 * listDegreeExcess rows (4*M/n) ≤ M ∨ Splice.Repairable rows h

theorem Test.bounded {rows : Fin p → List (Fin n)}
    (low : ∀ v, n * (occurrences (fun i => (rows i).toFinset) v).card ≤ 4*(∑ i, (rows i).length))
    (hn : 0 < n) : Test rows h := by
  left
  have eq : listDegreeExcess rows (4*(∑ i, (rows i).length)/n) = 0 := by
    exact sum_eq_zero fun v _ => Nat.sub_eq_zero_of_le
      ((Nat.le_div_iff_mul_le hn).mpr (by rw [mul_comm]; exact low v))
  rw [eq,mul_zero]
  exact Nat.zero_le _

theorem indexed (rows : Fin p → List (Fin n))
    (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) (h+4))
    (large : 2 ≤ h) (hn : 0 < n) (hp : 0 < p)
    (r : Range n p h (∑ i, (rows i).length)
      (eligible rows (4*(∑ i, (rows i).length)/p)).card) (safe : Test rows h) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) (h+4) ∧
      M ≤ 64*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  intro M
  rcases safe with small|safe
  · let D := 4*M/n
    let cut := clipListDegrees rows D
    have sub := clipListDegrees_sublist rows D
    have nd i := (sub i).nodup (ss i)
    have ok : HalfBridgeFree (Before cut) (h+4) :=
      localOrderAdmissible_of_sublist (half := true) ss sub free
    obtain ⟨degree,paid⟩ := clipListDegrees_counts rows D ss
    change (∑ i, (cut i).length) + listDegreeExcess rows D = M at paid
    change 10*listDegreeExcess rows D ≤ M at small
    exact budget cut nd large ok hn hp (by rw [Fintype.card_fin]; omega)
      (fun v => (degree v).trans_le (min_le_left ..)) (by omega) (by omega) r (eligible_mono (fun i => (sub i).length_le) _)
  let W := 4*M/n
  let copies := splitListVertices rows W
  have tall := r.tall
  have pos : 0 < W := Nat.div_pos (by omega) hn
  have raw := (regularization_list_counts rows ss (D := W) pos Nat.one_pos).1
  rw [Fintype.card_fin] at raw
  change Fintype.card (ListVertexBlockIndex rows W) ≤ n + M/W at raw
  have b : 31*(M/W) ≤ 8*n := Splice.room hn (by omega)
  obtain ⟨kept,sub,ok,share⟩ := safe
  have nd i := (sub i).nodup (splitListVertices_simple rows W i (ss i))
  have upper : (∑ i, (kept i).length) ≤ M :=
    sum_le_sum fun i _ => (sub i).length_le.trans (splitListVertices_length rows W i).le
  have degree (v : ListVertexBlockIndex rows W) :
      (occurrences (fun i => (kept i).toFinset) v).card ≤ W := by
    have orig : (occurrences (fun i => (copies i).toFinset) v).card ≤ W := by
      simp only [copies, splitListVertices_toFinset]
      exact splitVertices_degree _ pos _
    refine (card_le_card ?_).trans orig
    intro j hit
    exact mem_occurrences.mpr (List.mem_toFinset.mpr ((sub j).subset
      (List.mem_toFinset.mp ((mem_occurrences (marks := fun i => (kept i).toFinset)).mp hit))))
  exact budget kept nd large ok hn hp (show 31*Fintype.card (ListVertexBlockIndex rows W) ≤ 39*n by omega) degree upper share r
    (eligible_mono (fun i => (sub i).length_le.trans (splitListVertices_length rows W i).le) _)

theorem literal (rows : Fin p → List (Fin n))
    (distinct : Function.Injective rows) (ne : ∀ i, rows i ≠ [])
    (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) (h+4))
    (large : 2 ≤ h) (hn : 0 < n) (hp : 0 < p)
    (r : Range n p h (∑ i, (rows i).length)
      (eligible rows (4*(∑ i, (rows i).length)/p)).card) (safe : Test rows h) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) (h+4) ∧
      M ≤ 64*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  have tall := r.tall
  exact regularization_list_frozen_distinct_of_indexed (half := true) (k := h+4)
    rows distinct ne ss free (by omega) hn hp (by omega) (by decide)
    (fun _ => indexed rows ss free large hn hp r safe)

end OnlineReachabilityPreservers.AllCrossings
