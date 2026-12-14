import OnlineReachabilityPreservers.RaffleBudget

/-! A robust separation on short returns in the family of long paths. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Raffle
open Finset SharedBins
local notation "Before" => SourceAudit.BeforeIn
variable {n p k : ℕ} {rows : Fin p → List (Fin n)}

def longRows (rows : Fin p → List (Fin n)) :=
  univ.filter fun i => 4*mass rows/p < (rows i).length

def lengthsOf (rows : Fin p → List (Fin n)) (i : longRows rows) :=
  (rows i.val).length

def Test (rows : Fin p → List (Fin n)) (k : ℕ) :=
  ∃ (cut : longRows rows → List (Fin n)) (T : Type) (_ : Fintype T)
      (j : T → longRows rows) (x y : T → Fin n),
    (∀ i, (cut i).Sublist (rows i.val)) ∧ (∀ t, x t ≠ y t) ∧
    Affordable (lengthsOf rows) (4*mass rows/p) p (mass rows) cut j ∧
    Near (lengthsOf rows) cut j x y k

theorem excess_eq (rows : Fin p → List (Fin n)) :
    (∑ i, (lengthsOf rows i - 4*mass rows/p)) = listLengthExcess rows (4*mass rows/p) := by
  unfold lengthsOf
  rw [(longRows rows).sum_coe_sort (fun i => (rows i).length-4*mass rows/p)]
  unfold longRows listLengthExcess
  rw [sum_filter]
  exact sum_congr rfl fun i _ => by split <;> omega

theorem indexed (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) k)
    (two : 2 ≤ k) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ mass rows) (long : p ≤ mass rows) (test : Test rows k) :
    Cascade.Result n p k (mass rows) := by
  by_contra bad
  obtain ⟨large,high,_⟩ := Cascade.separation ss free two hn hp dense long bad
  obtain ⟨cut,T,inst,j,x,y,sub,ne,low,good⟩ := test
  have legal : BridgeFree (Before cut) k := by
    let src (i : longRows rows) := rows i.val
    have h : BridgeFree (Before src) k := by
      intro a len
      exact ⟨fun b => (free len).false
        (b.mapPaths Subtype.val Subtype.val_injective (fun _ _ _ e => e))⟩
    exact h.split_list_vertices_any id (fun {i _ _} e =>
      listBefore_of_sublist (paths := src) (ss i.val) (sub i) e)
  apply bad
  apply bands (fun i => (sub i).nodup (ss i.val)) legal hn hp dense (by omega)
    (lengthsOf rows) (fun i => (mem_filter.mp i.property).2) (fun i => (sub i).length_le)
    _ _ ne low good
  · unfold lengthsOf
    rw [(longRows rows).sum_coe_sort (fun i => (rows i).length)]
    exact sum_le_sum_of_subset (subset_univ _)
  rw [excess_eq]
  exact high

theorem necessary (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) k)
    (two : 2 ≤ k) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ mass rows) (long : p ≤ mass rows)
    (bad : ¬ Cascade.Result n p k (mass rows))
    {T : Type} [Fintype T] (cut : longRows rows → List (Fin n))
    (j : T → longRows rows) (x y : T → Fin n)
    (sub : ∀ i, (cut i).Sublist (rows i.val)) (ne : ∀ t, x t ≠ y t)
    (low : Affordable (lengthsOf rows) (4*mass rows/p) p (mass rows) cut j) :
    ∃ i l, Contact cut j x y k i l ∧
      (51*lengthsOf rows l < 50*lengthsOf rows i ∨ 51*lengthsOf rows i < 50*lengthsOf rows l) := by
  by_contra! no
  apply bad
  exact indexed ss free two hn hp dense long ⟨cut,T,inferInstance,j,x,y,sub,ne,low,
    fun i l contact => ⟨(no i l contact).1,(no i l contact).2⟩⟩

theorem literal (distinct : Function.Injective rows) (ne : ∀ i, rows i ≠ [])
    (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) k)
    (two : 2 ≤ k) (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows)
    (test : Test rows k) :
    ∃ v ≤ n, ∃ t ≤ p, ∃ out : Fin t → List (Fin v),
      Function.Injective out ∧ (∀ i, out i ≠ []) ∧
      (∀ i, (out i).Nodup) ∧ BridgeFree (Before out) k ∧
      mass rows ≤ 104*mass out ∧ mass out ≤ mass rows ∧ frozenListCaps n p (mass rows) out :=
  regularization_list_frozen_distinct_of_indexed (half := false) rows distinct ne ss free two hn hp dense
    (by decide) (fun long => indexed ss free two hn hp dense long test)

end OnlineReachabilityPreservers.Raffle
