import OnlineReachabilityPreservers.ZTwinFibers

/-! A maximizer on a rectangle controls both projections at once. -/
set_option autoImplicit false
noncomputable section
namespace OnlineReachabilityPreservers.Twin
open Finset
variable {n p k N P : ℕ} {half : Bool} {s : ℝ} {paths : Fin p → List (Fin n)}

def Bound (half : Bool) (k N P : ℕ) (s : ℝ) : Prop :=
  ∀ v ≤ N, ∀ q ≤ P, 0 < v → 0 < q → ∀ rows : Fin q → List (Fin v),
    (∀ i, (rows i).Nodup) → localOrderAdmissible half k rows →
    ((∑ i, (rows i).length : ℕ):ℝ) ≤ s*weight v q

structure Record (half : Bool) (k : ℕ) (paths : Fin p → List (Fin n)) (s : ℝ) : Prop where
  hn : 0 < n
  hp : 0 < p
  ss : ∀ i, (paths i).Nodup
  ok : localOrderAdmissible half k paths
  hs : 0 < s
  eq : s*weight n p = ((∑ i, (paths i).length : ℕ):ℝ)
  top : Bound half k n p s

theorem Record.projections (r : Record half k paths s) :
    Envelope (pieceIncidences paths univ) Prod.fst n s ∧
    Envelope (pieceIncidences paths univ) Prod.snd p s := by
  have key (T : Finset (Fin p × Fin n)) (sub : T ⊆ pieceIncidences paths univ) :
      (T.card:ℝ) ≤ s*weight (T.image Prod.snd).card (T.image Prod.fst).card := by
    by_cases h : T.Nonempty
    · obtain ⟨rows,ss,ok,total⟩ := power_restrict_incidences paths r.ss r.ok T sub
      rw [← total]
      exact r.top _ (by simpa using card_le_univ (T.image Prod.snd))
        _ (by simpa using card_le_univ (T.image Prod.fst))
        (card_pos.mpr (h.image _)) (card_pos.mpr (h.image _)) rows ss ok
    rw [not_nonempty_iff_eq_empty.mp h]
    simp [weight]
  constructor
  · intro T sub
    exact (key T sub).trans (mul_le_mul_of_nonneg_left
      (mono (by simpa using card_le_univ (T.image Prod.snd)) le_rfl) r.hs.le)
  intro T sub
  rw [swap]
  exact (key T sub).trans (mul_le_mul_of_nonneg_left
    (mono le_rfl (by simpa using card_le_univ (T.image Prod.fst))) r.hs.le)

theorem Record.loss (r : Record half k paths s)
    (big : 8*max n p ≤ ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    2*(listLengthExcess paths (4*M/p)+listDegreeExcess paths (4*M/n)) ≤ M := by
  intro M
  have a := r.projections.1.excess r.hp (show 8*p ≤ M by unfold M; omega) r.hs.le r.eq
  have b := r.projections.2.excess r.hn (show 8*n ≤ M by unfold M; omega)
    r.hs.le (by rw [swap]; exact r.eq)
  have l : 2*(listLengthExcess paths (4*M/p):ℝ) ≤ s*((n:ℝ)*root p) := by
    simpa only [listLengthExcess,projectionFiberCard_row,List.toFinset_card_of_nodup (r.ss _)] using a
  have d : 2*(listDegreeExcess paths (4*M/n):ℝ) ≤ s*((p:ℝ)*root n) := by
    simpa only [listDegreeExcess,projectionFiberCard_vertex] using b
  have e : s*weight n p = M := r.eq
  unfold weight at e
  exact_mod_cast (show 2*((listLengthExcess paths (4*M/p):ℝ)+listDegreeExcess paths (4*M/n)) ≤
    (M:ℝ) by linarith only [l,d,e])

theorem Record.literal (r : Record half k paths s) (two : 2 ≤ k)
    (big : 8*max n p ≤ ∑ i, (paths i).length) :
    Function.Injective paths ∧ ∀ i, paths i ≠ [] := by
  have length (i : Fin p) : 2 ≤ (paths i).length := by
    have a := r.projections.1.minimal (pieceIncidences_card r.ss univ)
      (by omega) r.hs.le r.eq i
    simpa only [projectionFiberCard_row,List.toFinset_card_of_nodup (r.ss _)] using a
  refine ⟨nontrivial_halfFree_paths_injective r.ss length two ?_,
    fun i empty => by simpa [empty] using length i⟩
  have free := r.ok
  cases half
  · exact BridgeFree.halfFree free
  exact free

end OnlineReachabilityPreservers.Twin
