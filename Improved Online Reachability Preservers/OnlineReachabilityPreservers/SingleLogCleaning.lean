import OnlineReachabilityPreservers.SingleLogProjection

/-! One logarithm suffices for either bridge exclusion at every cutoff. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset

theorem regularization_list_output_average_of_density_block {n p k C : ℕ} (half : Bool)
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths) (positive : 0 < ∑ i, (paths i).length)
    (T : Finset (Fin p × Fin n)) (sub : T ⊆ pieceIncidences paths univ) (hit : T.Nonempty)
    (rows : ProjectionWeakUniform T Prod.fst 64) (vertices : ProjectionWeakUniform T Prod.snd 64)
    (pc : 0<C)
    (r : (∑ i, (paths i).length)*(T.image Prod.fst).card ≤ C*T.card*p)
    (v : (∑ i, (paths i).length)*(T.image Prod.snd).card ≤ C*T.card*n) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ (25600*C)*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  intro M
  change 0 < M at positive
  let S := pieceIncidences paths univ
  have equal : S.card = M := pieceIncidences_card simple univ
  have present : S.Nonempty := hit.mono sub
  change M*_ ≤ _ at r v
  by_cases low : M ≤ (25600*C)*max n p
  · obtain ⟨⟨i,x⟩,_⟩ := present
    have room : M ≤ (25600*C)*max (min n M) (min p M) := by
      rw [← min_max_distrib_right,mul_min]
      exact le_min low (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) pc))
    obtain ⟨a,ha,b,hb,clean,ss,ok,keep,under,caps⟩ :=
      regularization_list_output_average_of_linear_mass_with_factor (k := k) half
        (lt_min (Nat.zero_lt_of_lt x.isLt) positive) (lt_min (Nat.zero_lt_of_lt i.isLt) positive)
        (min_le_right _ _) (min_le_right _ _) room
    exact ⟨a,ha.trans (min_le_left _ _),b,hb.trans (min_le_left _ _),clean,ss,ok,keep,under,caps⟩
  have large (size cap : ℕ) (pos : 0 < size) (fit : cap ≤ max n p)
      (density : M*size ≤ C*T.card*cap) : 25600 ≤ (T.card:ℝ)/size := by
    apply (le_div_iff₀ (Nat.cast_pos.mpr pos)).mpr
    have enough : 25600*size ≤ T.card := by
      by_contra! lt
      apply low
      apply Nat.le_of_mul_le_mul_right _ pos
      calc
        _ ≤ C*T.card*cap := density
        _ ≤ C*(25600*size)*max n p := Nat.mul_le_mul (Nat.mul_le_mul_left _ lt.le) fit
        _ = _ := by ring
    exact_mod_cast enough
  obtain ⟨a,ha,b,hb,clean,ss,ok,keep,under,caps⟩ :=
    exists_output_caps_from_weak_incidence_means half paths simple allowed T sub hit
      pc r v ((card_le_card sub).trans_eq equal) rows vertices
      (large _ _ (card_pos.mpr (hit.image Prod.fst)) (le_max_right _ _) r)
      (large _ _ (card_pos.mpr (hit.image Prod.snd)) (le_max_left _ _) v)
  exact ⟨a,ha,b,hb,clean,ss,ok,keep.trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right C (by decide : 1024 ≤ 25600))),under,caps⟩

/-- At the output averages, the retention factor depends on the mass
through one logarithm, uniformly over all cutoffs and both modes. -/
theorem regularization_list_output_average_single_log {n p k : ℕ} (half : Bool)
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths) (positive : 0 < ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ (25600*(1024*(Nat.log 2 M+1)))*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  intro M
  change 0 < M at positive
  let S := pieceIncidences paths univ
  let C := 1024*(Nat.log 2 M+1)
  have equal : S.card = M := pieceIncidences_card simple univ
  have present : S.Nonempty := card_pos.mp (equal.symm ▸ positive)
  obtain ⟨T,sub,hit,rows,vertices,rd,vd⟩ := exists_log_density_block Prod.fst Prod.snd present
  unfold LogBlockDensity at rd vd
  rw [equal] at rd vd
  have r : M*(T.image Prod.fst).card ≤ C*T.card*p :=
    rd.trans (Nat.mul_le_mul_left _ (by simpa using card_le_univ (S.image Prod.fst)))
  have v : M*(T.image Prod.snd).card ≤ C*T.card*n :=
    vd.trans (Nat.mul_le_mul_left _ (by simpa using card_le_univ (S.image Prod.snd)))
  exact regularization_list_output_average_of_density_block half paths simple allowed positive
    T sub hit rows vertices (by unfold C; positivity : 0<C) r v

/-- The indexed maximum under either exclusion rule. -/
theorem localOrderExtremal_output_average_single_log (n p k : ℕ) (half : Bool)
    (hn : 0 < n) (hp : 0 < p) :
    ∃ paths : Fin p → List (Fin n), (∀ i, (paths i).Nodup) ∧ localOrderAdmissible half k paths ∧
      (∀ other : Fin p → List (Fin n), (∀ i, (other i).Nodup) → localOrderAdmissible half k other →
        (∑ i, (other i).length) ≤ ∑ i, (paths i).length) ∧
      let M := ∑ i, (paths i).length
      ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
        (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
        M ≤ (25600*(1024*(Nat.log 2 M+1)))*(∑ i, (clean i).length) ∧
        (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨paths,simple,allowed,maximal,dense,_⟩ := localOrderExtremal_isDense n p k half hn hp
  exact ⟨paths,simple,allowed,maximal,regularization_list_output_average_single_log
    half paths simple allowed (hn.trans_le dense)⟩

/-- The exact-budget distinct extremum has the same witness when that
extremum is feasible and the cutoff is at least two. -/
theorem localOrderDistinctExtremal_output_average_single_log {n p k : ℕ} (half : Bool)
    (hn : 0 < n) (hp : 0 < p) (two : 2 ≤ k)
    (feasible : ∃ paths : Fin p → List (Fin n), Function.Injective paths ∧
      (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧ localOrderAdmissible half k paths) :
    ∃ paths : Fin p → List (Fin n), Function.Injective paths ∧
      (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧ localOrderAdmissible half k paths ∧
      (∀ other : Fin p → List (Fin n), Function.Injective other →
        (∀ i, other i ≠ [] ∧ (other i).Nodup) → localOrderAdmissible half k other →
        (∑ i, (other i).length) ≤ ∑ i, (paths i).length) ∧
      let M := ∑ i, (paths i).length
      ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
        Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧ (∀ i, (clean i).Nodup) ∧
        localOrderAdmissible half k clean ∧
        M ≤ (18*(25600*(1024*(Nat.log 2 M+1))))*(∑ i, (clean i).length) ∧
        (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨paths,distinct,rows,allowed,maximal,dense,_⟩ := localOrderDistinctExtremal_isDense half hp feasible
  exact ⟨paths,distinct,rows,allowed,maximal,
    regularization_list_output_average_distinct_of_indexed_with_retention
      paths distinct (fun i => (rows i).1) (fun i => (rows i).2) allowed two hn hp dense
      (fun _ => regularization_list_output_average_single_log half paths
        (fun i => (rows i).2) allowed (hn.trans_le dense))⟩

end OnlineReachabilityPreservers
