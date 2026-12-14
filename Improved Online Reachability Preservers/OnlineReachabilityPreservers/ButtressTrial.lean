import OnlineReachabilityPreservers.ButtressSelection

/-! In each trial rebuild the split obstruction family on the actual
trial lists. Their order need not agree with that of the input lists. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Buttress
open Finset IncidenceSample
variable {n p k r t : ℕ} {half : Bool} {Ω : Type*} [Fintype Ω] [Nonempty Ω]
  {rows : Fin p → List (Fin n)} {trial : Ω → Fin p → List (Fin n)}

abbrev mass (rows : Fin p → List (Fin n)) := ∑ i, (rows i).length
noncomputable abbrev cells (rows : Fin p → List (Fin n)) := pieceIncidences rows univ

def Frequent (half : Bool) (k r t : ℕ) (rows : Fin p → List (Fin n))
    (trial : Ω → Fin p → List (Fin n)) :=
  Large (fun i => splitSets half k (trial i)) r t (fun i => cells (trial i)) (cells rows)

theorem safeTrial (nd : ∀ j, (rows j).Nodup) (ss : ∀ i j, (trial i j).Nodup)
    (pos : 0 < r) (few : ¬ Frequent half k r t rows trial) :
    ∃ i, ∃ kept : Fin p → List (Fin n), (∀ j, (kept j).Sublist (trial i j)) ∧
      mass rows ≤ 2*(r*t)*mass kept ∧
      ∀ (A : Finset (Fin n)) (B : Finset (Fin p)) (D L : ℕ),
        localOrderAdmissible half k (listRegularizedPaths (restrictListPaths kept A B) D L) := by
  have empty (i) : ∅ ∉ splitSets half k (trial i) := by
    intro he
    obtain ⟨m,lo,_,eq⟩ := splitSets_size (ss i) he
    rw [card_empty] at eq
    omega
  obtain ⟨i,C,sub,pay,off⟩ := select empty pos few
  let kept := erasePieceIncidences (trial i) Cᶜ
  have under := erasePieceIncidences_sublist (trial i) Cᶜ
  have same : pieceIncidences kept univ = C := by
    ext x
    simp only [mem_pieceIncidences,mem_univ,true_and,kept,mem_erasePieceIncidences,
      mem_compl,not_not,Prod.mk.eta]
    exact ⟨And.right,fun m => ⟨(mem_pieceIncidences.mp (sub m)).2,m⟩⟩
  refine ⟨i,kept,under,?_,splitSets_hit ?_⟩
  · unfold cells at pay
    rw [pieceIncidences_card nd,← same,pieceIncidences_card (fun j => (under j).nodup (ss i j))] at pay
    exact pay
  intro e m
  by_contra! no
  exact off e m fun x on => by simpa using no x on

end OnlineReachabilityPreservers.Buttress
