import OnlineReachabilityPreservers.TangleBudget

/-! A robust separation on short returns in the family of long paths. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Tangle
open Finset SharedBins Raffle
local notation "Before" => SourceAudit.BeforeIn
variable {n p k : ℕ} {rows : Fin p → List (Fin n)}

def Passes (rows : Fin p → List (Fin n)) (k : ℕ) :=
  ∃ (cut : longRows rows → List (Fin n)) (T : Type) (_ : Fintype T)
      (F : T → List (Step (longRows rows) (Fin n))) (j : T → longRows rows) (x : T → Fin n),
    (∀ i, (cut i).Sublist (rows i.val)) ∧ (∀ t, Forest (F t)) ∧
    Allow (lengthsOf rows) (4*mass rows/p) p (mass rows) cut F ∧
    Cover cut k (Similar (lengthsOf rows)) F j x

theorem indexed (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) k)
    (two : 2 ≤ k) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ mass rows) (long : p ≤ mass rows) (test : Passes rows k) :
    Cascade.Result n p k (mass rows) := by
  by_contra bad
  obtain ⟨large,high,_⟩ := Cascade.separation ss free two hn hp dense long bad
  obtain ⟨cut,T,inst,F,j,x,sub,forest,low,good⟩ := test
  have legal : BridgeFree (Before cut) k := by
    let src (i : longRows rows) := rows i.val
    have h : BridgeFree (Before src) k := by
      intro a len
      exact ⟨fun b => (free len).false
        (b.mapPaths Subtype.val Subtype.val_injective (fun _ _ _ e => e))⟩
    exact h.split_list_vertices_any id (fun {i _ _} e =>
      listBefore_of_sublist (paths := src) (ss i.val) (sub i) e)
  apply bad
  apply Tangle.bands (fun i => (sub i).nodup (ss i.val)) legal hn hp dense (by omega)
    (lengthsOf rows) (fun i => (mem_filter.mp i.property).2) (fun i => (sub i).length_le)
    _ _ forest low good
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
    (F : T → List (Step (longRows rows) (Fin n))) (j : T → longRows rows) (x : T → Fin n)
    (sub : ∀ i, (cut i).Sublist (rows i.val)) (forest : ∀ t, Forest (F t))
    (low : Allow (lengthsOf rows) (4*mass rows/p) p (mass rows) cut F) :
    ∃ i a b es, Before cut i a b ∧ Walk cut b a es ∧ Forest es ∧ es.length ≤ k-3 ∧
      (∃ e ∈ es, ¬ Similar (lengthsOf rows) i e.1) ∧
      ¬ ∃ t, (∀ e ∈ F t, e ∈ es) ∧ Shows (j t) (x t) ((i,a,b)::es) := by
  by_contra! no
  apply bad
  apply Tangle.indexed ss free two hn hp dense long
  refine ⟨cut,T,inferInstance,F,j,x,sub,forest,low,?_⟩
  intro i a b es ab w simple len
  by_cases safe : ∀ e ∈ es, Similar (lengthsOf rows) i e.1
  · exact .inl safe
  push Not at safe
  exact .inr (no i a b es ab w simple len safe)

theorem literal (distinct : Function.Injective rows) (ne : ∀ i, rows i ≠ [])
    (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) k)
    (two : 2 ≤ k) (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows)
    (test : Passes rows k) :
    ∃ v ≤ n, ∃ t ≤ p, ∃ out : Fin t → List (Fin v),
      Function.Injective out ∧ (∀ i, out i ≠ []) ∧
      (∀ i, (out i).Nodup) ∧ BridgeFree (Before out) k ∧
      mass rows ≤ 104*mass out ∧ mass out ≤ mass rows ∧ frozenListCaps n p (mass rows) out :=
  regularization_list_frozen_distinct_of_indexed (half := false) rows distinct ne ss free two hn hp dense
    (by decide) (fun long => Tangle.indexed ss free two hn hp dense long test)

end OnlineReachabilityPreservers.Tangle
