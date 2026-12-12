import OnlineReachabilityPreservers.PeelFixed
import OnlineReachabilityPreservers.DetourFrozen

/-! A sufficient condition for the original-average bounds at any cutoff. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Peel
open Finset
variable {n p k : ℕ} {half : Bool}

def FixedTest (half : Bool) (k : ℕ) (rows : Fin p → List (Fin n)) : Prop :=
  let M := ∑ i, (rows i).length
  ∃ b d a C, 0 < b ∧ (∀ x, a x ≤ b) ∧ (∀ e ∈ C, Finset.Nonempty e) ∧
    (∀ e ∈ fixedSets half k rows (4*M/n) (4*M/p), ∃ c ∈ C, c ⊆ e) ∧
    Pays (pieceIncidences rows univ) C 4 7 b d a

theorem regularization_list_frozen_of_fixed_test (rows : Fin p → List (Fin n))
    (ss : ∀ i, (rows i).Nodup) (few : FixedTest half k rows)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (rows i).length) (long : p≤∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ 294*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  classical
  let M := ∑ i, (rows i).length
  obtain ⟨b,d,a,C,pos,rates,large,cover,pay⟩ := few
  obtain ⟨K,part,gain,hit⟩ := pay.keep pos rates large
  let kept := erasePieceIncidences rows Kᶜ
  have sub := erasePieceIncidences_sublist rows Kᶜ
  have nd (i) : (kept i).Nodup := (sub i).nodup (ss i)
  have eq : pieceIncidences kept univ = K := by
    ext z
    simp only [mem_pieceIncidences,mem_erasePieceIncidences,kept,mem_compl,not_not,mem_univ,true_and]
    exact ⟨And.right,fun on => ⟨(mem_pieceIncidences.mp (part on)).2,on⟩⟩
  rw [pieceIncidences_card ss,← eq,pieceIncidences_card nd] at gain
  have legal : localOrderAdmissible half k (listRegularizedPaths kept (4*M/n) (4*M/p)) := by
    apply fixedSets_hit sub gain
    rw [eq]
    intro e he inside
    obtain ⟨c,hc,small⟩ := cover e he
    exact hit c hc (small.trans inside)
  exact Detour.frozen_of_safe_blocks kept nd legal hn hp dense long
    (sum_le_sum fun i _ => (sub i).length_le) gain

theorem regularization_list_frozen_distinct_of_fixed_test (rows : Fin p → List (Fin n))
    (distinct : Function.Injective rows) (ne : ∀ i, rows i ≠ []) (ss : ∀ i, (rows i).Nodup)
    (free : localOrderAdmissible half k rows) (two : 2 ≤ k) (few : FixedTest half k rows)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ 294*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed rows distinct ne ss free two hn hp dense (by decide)
    (regularization_list_frozen_of_fixed_test rows ss few hn hp dense)

end OnlineReachabilityPreservers.Peel
