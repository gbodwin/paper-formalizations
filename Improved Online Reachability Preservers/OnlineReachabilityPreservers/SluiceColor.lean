import OnlineReachabilityPreservers.SluiceRows

/-! Once the two capacities hold on the same selection, color each
side globally. Each color quota costs at most one tenth of that selection. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Sluice
open Finset SharedBins
variable {n p r q D L : ℕ} (rows : Fin p → List (Fin n))

theorem color (ss : ∀ j, (rows j).Nodup)
    (pr : 0 < r) (pq : 0 < q) (bd : 30 ≤ D) (bl : 30 ≤ L)
    (left : ∀ x, (hits rows x).card ≤ r*D)
    (right : ∀ j, (SharedBins.marks rows j).card ≤ q*L) :
    ∃ (cut : Fin p → List (Fin n)) (f : Fin p → Fin r) (g : Fin n → Fin q),
      (∀ j, (cut j).Sublist (rows j)) ∧ (∀ x u, load (hits cut x) f u ≤ D) ∧
      (∀ j t, load (SharedBins.marks cut j) g t ≤ L) ∧ 4*mass rows ≤ 5*mass cut := by
  obtain ⟨f,A,sub,_,top,pay⟩ := quota (hits rows) univ pr bd
  obtain ⟨g,B,part,_,cap,cost⟩ := quota (SharedBins.marks rows) univ pq bl
  obtain ⟨cut,inside,l,h,both⟩ := overlap rows ss A B sub part
  have sum : (∑ j, (SharedBins.marks rows j).card) = mass rows :=
    sum_congr rfl fun j _ => List.toFinset_card_of_nodup (ss j)
  have one : score (hits rows) univ (r*D) = mass rows := by
    exact (sum_congr rfl fun x _ => min_eq_right (left x)).trans
      ((sum_occurrences _).trans sum)
  have two : score (SharedBins.marks rows) univ (q*L) = mass rows :=
    (sum_congr rfl fun j _ => min_eq_right (right j)).trans sum
  rw [one] at pay
  rw [two] at cost
  exact ⟨cut,f,g,inside,fun x u => (card_le_card (filter_subset_filter _ (l x))).trans (top x u),
    fun j t => (card_le_card (filter_subset_filter _ (h j))).trans (cap j t),by omega⟩

end OnlineReachabilityPreservers.Sluice
