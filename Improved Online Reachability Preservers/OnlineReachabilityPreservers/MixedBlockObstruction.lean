import OnlineReachabilityPreservers.MixedBlockPacking
import OnlineReachabilityPreservers.MixedBlockOutput

/-! A necessary packing obstruction for failure of the double-logarithmic bound. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.MixedBlock
open Finset
local notation "Before" => SourceAudit.BeforeIn

def DensePatterns {n p : ℕ} (rows : Fin p → List (Fin n)) (M : ℕ) : Prop :=
  let L := M/p
  (∀ T : Fin p → Finset (Fin n), (∀ i, T i ⊆ (rows i).toFinset) →
    Safe rows L T → 40*(∑ i, (T i).card) < M) ∧
  ∃ B : Finset (Finset (Fin p × Fin n)), (∀ e ∈ B, Pattern rows L e) ∧
    (B : Set (Finset (Fin p × Fin n))).PairwiseDisjoint id ∧
    M < 240*B.card ∧ 40*(∑ i, (gridMixed rows L i).card) < 240*B.card + M

def PersistentPacking {n p : ℕ} (rows : Fin p → List (Fin n)) : Prop :=
  let M := ∑ i, (rows i).length
  PersistentMixed rows ∧
  ∀ kept : Fin p → List (Fin n), (∀ i, (kept i).Sublist (rows i)) →
    (∀ ⦃i j x y⦄, i ≠ j → x ∈ kept i → x ∈ kept j → y ∈ kept i → y ∈ kept j → x = y) →
    (∀ P z B, ¬ SharedDeparture kept P z B) →
    M ≤ 10*∑ i, (kept i).length → DensePatterns kept M

theorem indexed {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6) (hn : 0<n) (hp : 0<p)
    (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (good : ¬ PersistentPacking rows) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ halfSixGridLoss n p M*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  intro M
  by_contra missing
  have persistent : PersistentMixed rows := Classical.byContradiction fun h =>
    missing (regularization_list_output_average_half_six_grid rows simple free hn hp dense long h)
  apply good
  refine ⟨persistent,?_⟩
  intro kept sub one safe lower
  have ss (i) := (sub i).nodup (simple i)
  have allowed : HalfBridgeFree (Before kept) 6 :=
    localOrderAdmissible_of_sublist (half := true) simple sub free
  have small (T : Fin p → Finset (Fin n)) (inside : ∀ i, T i ⊆ (kept i).toFinset)
      (ok : Safe kept (M/p) T) : 40*(∑ i, (T i).card) < M := by
    by_contra! enough
    exact missing (output ss allowed one hn hp dense long
      (sum_le_sum fun i _ => (sub i).length_le) inside enough ok)
  obtain ⟨B,pat,disj,T,within,ok,credit⟩ := pack_or_keep kept (M/p)
  have few := small T (fun i => (within i).trans (filter_subset ..)) ok
  have mixed : (∑ i, (kept i).length) < 2*∑ i, (gridMixed kept (M/p) i).card :=
    persistent kept sub one safe lower
  change M ≤ 10*∑ i, (kept i).length at lower
  refine ⟨small,B,pat,disj,by omega,?_⟩
  change 40*(∑ i, (gridMixed kept (M/p) i).card) < 240*B.card + M
  omega

theorem literal {n p : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6)
    (hn : 0<n) (hp : 0<p) (dense : n ≤ ∑ i, (rows i).length) (good : ¬ PersistentPacking rows) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 6 ∧
      M ≤ (18*halfSixGridLoss n p M)*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨v,hv,q,hq,out,inj,ne,nd,ok,mass,cap,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention (half := true)
      (retention := halfSixGridLoss n p (∑ i, (rows i).length)) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense
      (fun long => indexed rows
        (fun i => (valid i).2) free hn hp dense long good)
  exact ⟨v,hv,q,hq,out,inj,fun i => ⟨ne i,nd i⟩,ok,mass,cap,caps⟩

end OnlineReachabilityPreservers.MixedBlock
