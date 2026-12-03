import OnlineReachabilityPreservers.DensityRectanglePacking
import OnlineReachabilityPreservers.OutputAverageDistinctCleaning

/-! Factor-four output-average path cleaning with logarithmic-square mass loss. -/

namespace OnlineReachabilityPreservers

open Finset

/-- A factor-four incidence subset converts to a path witness at its
occupied vertex and row counts, preserving its exact mass. -/
theorem factor_four_path_witness_from_incidences {n p k : ℕ} (half : Bool)
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths)
    (T : Finset (Fin p × Fin n)) (within : T ⊆ pieceIncidences paths univ)
    (rowCaps : ∀ a ∈ T.image Prod.fst,
      ((T.card:ℝ)/(T.image Prod.fst).card)/4 ≤ projectionFiberCard T Prod.fst a ∧
      (projectionFiberCard T Prod.fst a:ℝ) ≤ 4*((T.card:ℝ)/(T.image Prod.fst).card))
    (vertexCaps : ∀ b ∈ T.image Prod.snd,
      ((T.card:ℝ)/(T.image Prod.snd).card)/4 ≤ projectionFiberCard T Prod.snd b ∧
      (projectionFiberCard T Prod.snd b:ℝ) ≤ 4*((T.card:ℝ)/(T.image Prod.snd).card)) :
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      (∑ i, (clean i).length) = T.card ∧ listOutputAverageCaps clean := by
  classical
  let S := pieceIncidences paths univ
  let A := T.image Prod.snd
  let B := T.image Prod.fst
  let rows := erasePieceIncidences paths (S \ T)
  have sub (i : Fin p) : (rows i).Sublist (paths i) := erasePieceIncidences_sublist _ _ _
  have rowSimple (i : Fin p) : (rows i).Nodup := (sub i).nodup (simple i)
  have inside : pieceIncidences rows univ = T := by
    dsimp only [rows]
    rw [pieceIncidences_erase,show pieceIncidences paths univ = S from rfl,sdiff_sdiff_right_self]
    exact inter_eq_right.mpr within
  have hits (i : Fin p) (v : Fin n) (on : v ∈ rows i) : (i,v) ∈ T :=
    inside ▸ mem_pieceIncidences.mpr ⟨mem_univ _,on⟩
  let restricted := restrictListPaths rows A B
  have simple' (i : B) : (restricted i).Nodup := restrictListPath_nodup (rowSimple i.val) A
  have legalRows := localOrderAdmissible_of_sublist simple sub allowed
  have legal' : localOrderAdmissible half k restricted := by
    cases half
    · exact restrictListPaths_fullFree rowSimple legalRows A B
    · exact restrictListPaths_halfFree rowSimple legalRows A B
  have rowCount (i : B) : (restricted i).length = projectionFiberCard T Prod.fst i.val := by
    have all : (rows i.val).toFinset ⊆ A := fun v on => mem_image_of_mem Prod.snd
      (hits _ _ (List.mem_toFinset.mp on))
    change (restrictListPath (rows i.val) A).length = _
    rw [restrictListPath_length (rowSimple i.val),inter_eq_left.mpr all,← inside,projectionFiberCard_row]
  have vertexCount (v : A) : (occurrences (fun i => (restricted i).toFinset) v).card =
      projectionFiberCard T Prod.snd v.val := by
    let emb : B ↪ Fin p := ⟨Subtype.val,Subtype.val_injective⟩
    have image : (occurrences (fun i => (restricted i).toFinset) v).map emb =
        occurrences (fun i => (rows i).toFinset) v.val := by
      ext i
      simp only [mem_map,mem_occurrences,List.mem_toFinset]
      constructor
      · rintro ⟨j,has,rfl⟩
        exact mem_restrictListPath.mp has
      · intro has
        let j : B := ⟨i,mem_image_of_mem Prod.fst (hits _ _ has)⟩
        exact ⟨j,mem_restrictListPath.mpr has,rfl⟩
    rw [← inside,projectionFiberCard_vertex,← image,card_map]
  have mass : (∑ i : B, (restricted i).length) = T.card := by
    simp_rw [rowCount]
    rw [B.sum_coe_sort]
    exact (card_eq_sum_card_image Prod.fst T).symm
  have caps : listOutputAverageCaps restricted := by
    unfold listOutputAverageCaps
    dsimp only
    rw [mass]
    simp only [Fintype.card_coe, vertexCount,rowCount]
    exact ⟨fun v => vertexCaps v.val v.property,fun i => rowCaps i.val i.property⟩
  obtain ⟨cleanSimple,cleanLegal,cleanMass,degrees,lengths⟩ :=
    relabelListPathsFin_spec restricted simple' legal'
  let clean := relabelListPathsFin restricted
  have cleanCaps : listOutputAverageCaps clean := by
    unfold listOutputAverageCaps at caps ⊢
    simp only [clean,cleanMass,Fintype.card_fin]
    exact ⟨fun v => by rw [degrees]; exact caps.1 _,fun i => by rw [lengths]; exact caps.2 _⟩
  refine ⟨Fintype.card A,?_,Fintype.card B,?_,clean,cleanSimple,cleanLegal,cleanMass.trans mass,cleanCaps⟩
  · simpa only [Fintype.card_coe,Fintype.card_fin] using card_le_univ A
  · simpa only [Fintype.card_coe,Fintype.card_fin] using card_le_univ B

local notation "Before" => SourceAudit.BeforeIn

private theorem mass_bound_at_min {M support factor : ℕ} (positive : 0 < factor)
    (bound : M ≤ factor*support) : M ≤ factor*min support M := by
  rcases le_total support M with smaller | larger
  · rwa [min_eq_left smaller]
  · rw [min_eq_right larger]
    exact Nat.le_mul_of_pos_left _ positive

private def spanningRowFamily (width : ℕ) (_ : Fin 1) : List (Fin width) := List.finRange width

private theorem spanningRowFamily_spec (width cutoff : ℕ) :
    (∀ i, (spanningRowFamily width i).Nodup) ∧
      BridgeFree (Before (spanningRowFamily width)) cutoff ∧
      (∑ i, (spanningRowFamily width i).length) = width ∧
      listOutputAverageCaps (spanningRowFamily width) := by
  have simple (i : Fin 1) : (spanningRowFamily width i).Nodup := List.nodup_finRange width
  have free : BridgeFree (Before (spanningRowFamily width)) cutoff :=
    fun _ _ => ⟨fun bridge => bridge.river_ne_arc 0 (Subsingleton.elim _ _)⟩
  have degree (v : Fin width) :
      (occurrences (fun i => (spanningRowFamily width i).toFinset) v).card = 1 := by
    simp [occurrences,spanningRowFamily]
  refine ⟨simple,free,by simp [spanningRowFamily],?_⟩
  exact outputAverageCaps_of_uniform (l := width) _ simple degree (by simp [spanningRowFamily])

/-- Factor-four caps at the output means through any given cutoff,
with logarithmic-square loss in the indexed convention. -/
theorem regularization_list_output_average_factor_four_polylogarithmic {n p k : ℕ} (half : Bool)
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths) (positive : 0 < ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ (2^35*(Nat.log 2 M+1)^2)*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  classical
  let S := pieceIncidences paths univ
  let M := ∑ i, (paths i).length
  let factor := 2^35*(Nat.log 2 M+1)^2
  have equal : S.card = M := pieceIncidences_card simple univ
  have present : S.Nonempty := card_pos.mp (equal.symm ▸ positive)
  obtain ⟨⟨i,v⟩,_⟩ := present
  have nPos : 1 ≤ n := Nat.zero_lt_of_lt v.isLt
  have pPos : 1 ≤ p := Nat.zero_lt_of_lt i.isLt
  have factorPos : 0 < factor := by dsimp [factor]; positivity
  have larger : 102400*(Nat.log 2 M+1)^2 ≤ factor :=
    Nat.mul_le_mul_right _ (by decide : 102400 ≤ 2^35)
  have fromFull {n' p' : ℕ} {clean : Fin p' → List (Fin n')} (free : BridgeFree (Before clean) k) :
      localOrderAdmissible half k clean := by cases half; exacts [free,free.halfFree]
  rcases factor_four_incidence_subset_or_low_mean S (card_pos.mp (equal.symm ▸ positive)) with
    rowBound | vertexBound | ⟨T,sub,_nonempty,retained,rowCaps,vertexCaps⟩
  · rw [equal] at rowBound
    let q := min p M
    let rows (_ : Fin q) : List (Fin 1) := [0]
    have fits : M ≤ factor*q := mass_bound_at_min factorPos
      (rowBound.trans (Nat.mul_le_mul larger (by simpa using card_le_univ (S.image Prod.fst))))
    have simple' (i : Fin q) : (rows i).Nodup := by simp [rows]
    have free : BridgeFree (Before rows) k := fun _ _ => ⟨fun b => listBefore_ne b.riverStep (Subsingleton.elim _ _)⟩
    have degrees (v : Fin 1) : (occurrences (fun i => (rows i).toFinset) v).card = q := by
      have hit : v = 0 := Subsingleton.elim _ _
      rw [hit]
      simp [occurrences,rows]
    have mass : ∑ i, (rows i).length = q := by simp [rows]
    exact ⟨1,nPos,q,min_le_left _ _,rows,simple',fromFull free,mass.symm ▸ fits,
      mass.symm ▸ min_le_right _ _,outputAverageCaps_of_uniform (l := 1) rows simple' degrees (by simp [rows])⟩
  · rw [equal] at vertexBound
    let q := min n M
    have fits : M ≤ factor*q := mass_bound_at_min factorPos
      (vertexBound.trans (Nat.mul_le_mul larger (by simpa using card_le_univ (S.image Prod.snd))))
    obtain ⟨simple',free,mass,caps⟩ := spanningRowFamily_spec q k
    exact ⟨q,min_le_left _ _,1,pPos,spanningRowFamily q,simple',fromFull free,mass.symm ▸ fits,
      mass.symm ▸ min_le_right _ _,caps⟩
  · obtain ⟨n',vn,p',pn,clean,cleanSimple,cleanLegal,mass,caps⟩ :=
      factor_four_path_witness_from_incidences half paths simple allowed T sub rowCaps vertexCaps
    rw [equal] at retained
    exact ⟨n',vn,p',pn,clean,cleanSimple,cleanLegal,mass.symm ▸ retained,
      mass.symm ▸ (card_le_card sub).trans_eq equal,caps⟩

/-- Distinct nonempty output rows obtained using the same cutoff and
four output-average caps with logarithmic-square loss. -/
theorem regularization_literal_output_average_factor_four_polylogarithmic {n p k : ℕ} (half : Bool)
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (present : ∀ i, paths i ≠ []) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths) (two : 2 ≤ k) (hn : 0 < n) (hp : 0 < p) :
    let M := ∑ i, (paths i).length
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧ (∀ i, (clean i).Nodup) ∧
      localOrderAdmissible half k clean ∧
      M ≤ (18*(2^35*(Nat.log 2 M+1)^2))*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  let M := ∑ i, (paths i).length
  by_cases dense : n ≤ M
  · exact regularization_list_output_average_distinct_of_indexed_with_retention paths distinct present simple
      allowed two hn hp dense
      (fun _ => regularization_list_output_average_factor_four_polylogarithmic half paths simple allowed
        (hn.trans_le dense))
  · let first : Fin p := ⟨0,hp⟩
    have positive : 0 < M := (List.length_pos_of_ne_nil (present first)).trans_le
      (single_le_sum (fun i _ => Nat.zero_le (paths i).length) (mem_univ first))
    obtain ⟨simple',free,mass,caps⟩ := spanningRowFamily_spec M k
    have rowPresent (i : Fin 1) : spanningRowFamily M i ≠ [] :=
      List.length_pos_iff.mp (by simpa [spanningRowFamily] using positive)
    have legal : localOrderAdmissible half k (spanningRowFamily M) := by
      cases half
      · exact free
      · exact free.halfFree
    have retained : M ≤ (18*(2^35*(Nat.log 2 M+1)^2))*M :=
      Nat.le_mul_of_pos_left _ (by positivity)
    exact ⟨M,(lt_of_not_ge dense).le,1,hp,spanningRowFamily M,
      fun _ _ _ => Subsingleton.elim _ _,rowPresent,simple',legal,
      mass.symm ▸ retained,mass.le,caps⟩

/-- The unrestricted indexed extremum at any cutoff has an output-average
factor-four witness with logarithmic-square mass loss. -/
theorem localOrderExtremal_output_average_factor_four_polylogarithmic (n p k : ℕ) (half : Bool)
    (hn : 0 < n) (hp : 0 < p) :
    ∃ paths : Fin p → List (Fin n), (∀ i, (paths i).Nodup) ∧ localOrderAdmissible half k paths ∧
      (∀ other : Fin p → List (Fin n), (∀ i, (other i).Nodup) → localOrderAdmissible half k other →
        (∑ i, (other i).length) ≤ ∑ i, (paths i).length) ∧
      let M := ∑ i, (paths i).length
      ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
        (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
        M ≤ (2^35*(Nat.log 2 M+1)^2)*(∑ i, (clean i).length) ∧
        (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨paths,simple,allowed,maximal,dense,_⟩ := localOrderExtremal_isDense n p k half hn hp
  exact ⟨paths,simple,allowed,maximal,regularization_list_output_average_factor_four_polylogarithmic
    half paths simple allowed (hn.trans_le dense)⟩

/-- The exact-budget distinct extremum has the same witness when that
extremum is feasible and the cutoff is at least two. -/
theorem localOrderDistinctExtremal_output_average_factor_four_polylogarithmic {n p k : ℕ} (half : Bool)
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
        M ≤ (18*(2^35*(Nat.log 2 M+1)^2))*(∑ i, (clean i).length) ∧
        (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨paths,distinct,rows,allowed,maximal,_,_⟩ := localOrderDistinctExtremal_isDense half hp feasible
  exact ⟨paths,distinct,rows,allowed,maximal,regularization_literal_output_average_factor_four_polylogarithmic
    half paths distinct (fun i => (rows i).1) (fun i => (rows i).2) allowed two hn hp⟩

end OnlineReachabilityPreservers
