import OnlineReachabilityPreservers.ZoneEmberBudget

/-! Uniform starting-average cleaning under either a degree excess bound or a repair of the degree copies. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Ember
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}
variable {W M K T s : ℕ}

open scoped Sigma.Lex

def Test (rows : Fin p → List (Fin n)) (h : ℕ) : Prop :=
  let M := ∑ i, (rows i).length
  4 * listDegreeExcess rows (4*M/n) ≤ M ∨
    let copies := splitListVertices rows (4*M/n)
    ∃ kept, (∀ i, List.Sublist (kept i) (copies i)) ∧ HalfBridgeFree (Before kept) (h+4) ∧
      7*M ≤ 8*∑ i, (kept i).length

theorem Test.of_previous (safe : AllCrossings.Test rows h) : Test rows h := by
  rcases safe with small | ⟨kept,sub,ok,share⟩
  · exact .inl (by omega)
  exact .inr ⟨kept,sub,ok,by omega⟩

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
    (r : Region n p (∑ i, (rows i).length)) (safe : Test rows h) :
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
    change 4*listDegreeExcess rows D ≤ M at small
    exact budget (src := cut) (M := M) nd large ok r hn hp (by omega)
      (fun v => (degree v).trans_le (min_le_left ..)) (.inl ⟨le_rfl,by omega⟩)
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
  exact transfer kept nd large ok r hn hp upper degree (show 31*Fintype.card (ListVertexBlockIndex rows W) ≤ 39*n by omega) share

theorem literal (rows : Fin p → List (Fin n))
    (distinct : Function.Injective rows) (ne : ∀ i, rows i ≠ [])
    (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) (h+4))
    (large : 2 ≤ h) (hn : 0 < n) (hp : 0 < p)
    (r : Region n p (∑ i, (rows i).length)) (safe : Test rows h) :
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

end OnlineReachabilityPreservers.Detour.Ember
