import OnlineReachabilityPreservers.FrozenDistinctCleaning
import OnlineReachabilityPreservers.FrozenHalfFourConflicts
import OnlineReachabilityPreservers.SynchronizedDistinctRowCycles

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn

private theorem synchronized_row_mass_bound {M K T a b : ℕ} (positive : 0<M) (denom : 0<b)
    (inputShare : a*M≤b*K) (upper : T≤M) (trimmed : 31*M*K≤(31*M+16*K)*T) :
    (31*(a:ℝ)/(31*b+16*a))*(M:ℝ)≤T := by
  have m : (0:ℝ)<M := by exact_mod_cast positive
  have bPos : (0:ℝ)<b := by exact_mod_cast denom
  have fee : (31:ℝ)*M*K≤(31*(M:ℝ)+16*K)*T := by exact_mod_cast trimmed
  have share : (a:ℝ)*M≤(b:ℝ)*K := by exact_mod_cast inputShare
  have tCap : (T:ℝ)≤M := by exact_mod_cast upper
  have product := mul_nonneg (sub_nonneg.mpr share)
    (show 0≤31*(M:ℝ)-16*(T:ℝ) by linarith only [tCap,m])
  have scaled := mul_le_mul_of_nonneg_left fee bPos.le
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0<31*(b:ℝ)+16*a)).mpr
  apply (mul_le_mul_iff_right₀ m).mp
  nlinarith only [product,scaled]

private theorem synchronized_degree_crop_score {M T C : ℕ} {share : ℝ} (positive : 0<M)
    (upper : T≤M) (capacity : 31*M≤8*C) (lower : share*(M:ℝ)≤T) :
    (share-(2/31)*share^2)*(M:ℝ)≤(T:ℝ)-(T:ℝ)^2/(4*(C:ℝ)) := by
  have m : (0:ℝ)<M := by exact_mod_cast positive
  have cap : (31:ℝ)*M≤8*(C:ℝ) := by exact_mod_cast capacity
  have tCap : (T:ℝ)≤M := by exact_mod_cast upper
  have capPos : (0:ℝ)<4*(C:ℝ) := by linarith only [m,cap]
  have basePos : (0:ℝ)<31*(M:ℝ) := by positivity
  have fee : (T:ℝ)^2/(4*(C:ℝ))≤2*(T:ℝ)^2/(31*(M:ℝ)) := by
    apply (div_le_iff₀ capPos).mpr
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ basePos).mpr
    have scaled := mul_le_mul_of_nonneg_right cap (sq_nonneg (T:ℝ))
    nlinarith only [scaled]
  let paid := share*(M:ℝ)
  have incr : paid-2*paid^2/(31*(M:ℝ))≤(T:ℝ)-2*(T:ℝ)^2/(31*(M:ℝ)) := by
    have within : paid≤T := lower
    have factor : 0≤31*(M:ℝ)-2*((T:ℝ)+paid) := by linarith only [within,tCap,m]
    have trade := mul_nonneg (sub_nonneg.mpr within) factor
    apply (mul_le_mul_iff_right₀ basePos).mp
    calc
      _ = (31*(M:ℝ))*paid-2*paid^2 := by
        rw [mul_sub,mul_comm _ (2*paid^2/(31*(M:ℝ))),div_mul_cancel₀ _ basePos.ne']
      _ ≤ (31*(M:ℝ))*T-2*(T:ℝ)^2 := by nlinarith only [trade]
      _ = _ := by
        rw [mul_sub,mul_comm _ (2*(T:ℝ)^2/(31*(M:ℝ))),div_mul_cancel₀ _ basePos.ne']
  have eq : (share-(2/31)*share^2)*(M:ℝ)=paid-2*paid^2/(31*(M:ℝ)) := by
    dsimp only [paid]
    field_simp [m.ne']
  rw [eq]
  exact incr.trans (sub_le_sub_left fee _)

private theorem synchronized_floor_capacity {M q : ℕ} (positive : 0<q) (large : 8*q≤M) :
    31*M≤8*((4*M/q)*q) := by
  have rounded := four_average_width_product positive (M := M)
  omega

/-- Once the width-capped rows fit the original row budget, splitting
vertices restores the full-degree profile at the original width. -/
theorem regularization_list_frozen_full_of_width_capped_rows {I : Type*} [LinearOrder I] [Fintype I]
    {n p M cutoff retention : ℕ} {share : ℝ}
    (rows : I → List (Fin n)) (simple : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) cutoff)
    (hn : 0<n) (hp : 0<p) (dense : 8*n≤M) (long : p≤M) (keeps : 0<retention)
    (rowFit : Fintype.card I≤p) (length : ∀ i, (rows i).length≤4*M/p)
    (massUpper : (∑ i, (rows i).length)≤M) (rowPaid : share*(M:ℝ)≤((∑ i, (rows i).length : ℕ):ℝ))
    (score : 1/(retention:ℝ)+1/2≤share-(2/31)*share^2) :
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) cutoff ∧
      M≤retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  let D := 4*M/n
  let T := ∑ i, (rows i).length
  have m : 0<M := by omega
  have fitsN : n≤M := by omega
  have positiveD : 0<D := (four_average_width hn fitsN).1
  let copies := splitListVertices rows D
  have copiedSimple (i : I) : (copies i).Nodup := splitListVertices_simple rows D i (simple i)
  have copiedFree : localOrderAdmissible false cutoff copies :=
    free.split_list_vertices_any (·.fst) (fun {i _ _} => splitListVertices_step (simple i))
  have copiedMass : (∑ i, (copies i).length)=T := sum_congr rfl fun i _ => splitListVertices_length rows D i
  obtain ⟨full,filled,remainder⟩ := splitListVertices_full_block_profile rows positiveD
  have degree (v : ListVertexBlockIndex rows D) : (occurrences (fun i => (copies i).toFinset) v).card≤D := by
    simpa only [copies,splitListVertices_toFinset] using
      splitVertices_degree (fun i => (rows i).toFinset) positiveD v
  refine regularization_list_frozen_trim_vertices_quadratic_of_width copies copiedSimple copiedFree hn hp fitsN long keeps
    full filled (remainder.le.trans_eq (Fintype.card_fin n)) rowFit
    (fun i => (splitListVertices_length rows D i).trans_le (length i)) degree (copiedMass.trans_le massUpper) ?_
  dsimp only
  rw [copiedMass]
  have realP : (0:ℝ)<p := by exact_mod_cast hp
  have realM : (0:ℝ)<M := by exact_mod_cast m
  have rowLimit : (Fintype.card I:ℝ)≤p := Nat.cast_le.mpr rowFit
  have chargeRows : (M:ℝ)/(4*(p:ℝ))*(Fintype.card I:ℝ)≤(M:ℝ)/4 := calc
    _ ≤ (M:ℝ)/(4*(p:ℝ))*(p:ℝ) := mul_le_mul_of_nonneg_left rowLimit (by positivity)
    _ = _ := by field_simp [realP.ne']
  have paid := synchronized_degree_crop_score m massUpper (synchronized_floor_capacity hn dense) rowPaid
  have target := mul_le_mul_of_nonneg_right score realM.le
  rw [add_mul,div_mul_eq_mul_div,one_mul,div_mul_eq_mul_div,one_mul] at target
  linarith only [paid,target,chargeRows]

/-- Trim any family of bounded pieces fitting the mirrored cut budget.
K is the surviving mass, while M fixes both original averages. -/
theorem regularization_list_frozen_full_of_packed_blocks {n p M K a b retention cutoff : ℕ}
    {paths : Fin p → List (Fin n)} {cuts : Finset (PackedBoundary paths)}
    (pieces : PackedBlockIndex cuts → List (Fin n))
    (nd : ∀ i, (pieces i).Nodup) (piecesFree : BridgeFree (Before pieces) cutoff)
    (piecesMass : (∑ i, (pieces i).length) = K)
    (length : ∀ i, (pieces i).length ≤ 4*M/p)
    (mirrored : cuts.card ≤ 2*(K/(4*M/p)))
    (hn : 0<n) (hp : 0<p) (dense : 8*n≤M) (long : 8*p≤M) (denom : 0<b) (keeps : 0<retention)
    (upper : K≤M) (initial : a*M≤b*K)
    (score : let x : ℝ := 31*(a:ℝ)/(31*b+16*a)
      1/(retention:ℝ)+1/2 ≤ x-(2/31)*x^2) :
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) cutoff ∧
      M≤retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  let L := 4*M/p
  have m : 0<M := by omega
  have fitsP : p≤M := by omega
  have charge : 31*M*(K/L)≤8*p*K := calc
    _ ≤ 8*(L*p)*(K/L) := Nat.mul_le_mul_right _ (synchronized_floor_capacity hp long)
    _ = (8*p)*((K/L)*L) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  have expansion : (31*M)*(univ : Finset (PackedBlockIndex cuts)).card≤(31*M+16*K)*p := by
    rw [card_univ,packedBlockIndex_card,Fintype.card_fin]
    calc
      _ ≤ (31*M)*(p+2*(K/L)) := Nat.mul_le_mul_left _ (Nat.add_le_add_left mirrored _)
      _ = (31*M)*p+2*(31*M*(K/L)) := by ring
      _ ≤ (31*M)*p+2*(8*p*K) := Nat.add_le_add_left (Nat.mul_le_mul_left _ charge) _
      _ = _ := by ring
  obtain ⟨B,_,rowFit,rowPaid⟩ := trim_weights_ratio univ (fun i => (pieces i).length)
    (show 31*M≤31*M+16*K by omega) expansion
  let kept (i : B) := pieces i.val
  let T := ∑ i, (kept i).length
  have keptMass : T=∑ i ∈ B, (pieces i).length := B.sum_coe_sort (fun i => (pieces i).length)
  have massUpper : T≤M := by
    rw [keptMass]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun _ _ _ => Nat.zero_le _)).trans
      (piecesMass.trans_le upper)
  rw [piecesMass,← keptMass] at rowPaid
  have Tpaid := synchronized_row_mass_bound m denom initial massUpper rowPaid
  have keptSimple (i : B) : (kept i).Nodup := nd i.val
  have keptFree : BridgeFree (Before kept) cutoff := by
    intro k size
    exact ⟨fun bridge => (piecesFree size).false
      (bridge.mapPaths Subtype.val Subtype.val_injective (fun _ _ _ step => step))⟩
  exact regularization_list_frozen_full_of_width_capped_rows kept keptSimple keptFree
    hn hp dense fitsP keeps (by simpa only [Fintype.card_coe] using rowFit)
    (fun i => length i.val) massUpper Tpaid score

/-- Cut the rows together with their reverse partners, keep a heavy
subfamily within the original row budget, and then split and trim the
vertices. The premise pays the original lower caps from the retained mass. -/
theorem regularization_list_frozen_full_of_safe_synchronized_splits {n p M a b retention cutoff : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : BridgeFree (Before paths) cutoff) (largeCutoff : 7≤cutoff)
    (safe : ∀ (indexes : PackedPathRanks paths) (selected : Finset (PackedBoundary paths)),
      BridgeFree (Before (packedPathPiece indexes
        (synchronizedCuts selected (oppositeCutPartner indexes)))) cutoff)
    (hn : 0<n) (hp : 0<p) (dense : 8*n≤M) (long : 8*p≤M) (denom : 0<b) (keeps : 0<retention)
    (upper : (∑ i, (paths i).length)≤M) (initial : a*M≤b*(∑ i, (paths i).length))
    (score : let x : ℝ := 31*(a:ℝ)/(31*b+16*a)
      1/(retention:ℝ)+1/2 ≤ x-(2/31)*x^2) :
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) cutoff ∧
      M≤retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  let K := ∑ i, (paths i).length
  let L := 4*M/p
  have fitsP : p≤M := by omega
  have positiveL : 0<L := (four_average_width hp fitsP).1
  obtain ⟨indexes⟩ := exists_packedPathRanks paths simple (fun _ short => free (short.trans (by omega)))
  let selected := baseRankCuts (fun i => (paths i).length) L
  let cuts := synchronizedCuts selected (oppositeCutPartner indexes)
  let pieces := packedPathPiece indexes cuts
  have piecesMass : (∑ i, (pieces i).length)=K := packedPathPiece_sum simple indexes cuts
  have piecesFree : BridgeFree (Before pieces) cutoff :=
    safe indexes selected
  have length (i : PackedBlockIndex cuts) : (pieces i).length≤L :=
    packedPathPiece_length simple indexes cuts i positiveL (fun _ h => mem_union_left _ h)
  have base : selected.card≤K/L := baseRankCuts_card (fun i => (paths i).length) positiveL
  have mirrored : cuts.card≤2*(K/L) := (synchronizedCuts_card selected (oppositeCutPartner indexes)).trans
    (Nat.mul_le_mul_left _ base)
  exact regularization_list_frozen_full_of_packed_blocks (paths := paths) (cuts := cuts)
    pieces (packedPathPiece_simple simple indexes cuts) piecesFree piecesMass length mirrored
    hn hp dense long denom keeps upper initial score

theorem regularization_list_frozen_full_of_synchronized_kept_mass {n p M a b retention cutoff : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : BridgeFree (Before paths) cutoff) (largeCutoff : 7≤cutoff)
    (cycleFree : NoDistinctRowComparisonCyclesThrough paths (cutoff-4))
    (hn : 0<n) (hp : 0<p) (dense : 8*n≤M) (long : 8*p≤M) (denom : 0<b) (keeps : 0<retention)
    (upper : (∑ i, (paths i).length)≤M) (initial : a*M≤b*(∑ i, (paths i).length))
    (score : let x : ℝ := 31*(a:ℝ)/(31*b+16*a)
      1/(retention:ℝ)+1/2 ≤ x-(2/31)*x^2) :
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) cutoff ∧
      M≤retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_full_of_safe_synchronized_splits paths simple free largeCutoff
    (fun indexes => packedPathPiece_fullFree_of_no_distinct_row_cycles simple indexes free largeCutoff cycleFree)
    hn hp dense long denom keeps upper initial score

/-- The row-first construction keeps one eighth of the original mass
when the short closed comparison chains on distinct rows are excluded. -/
theorem regularization_list_frozen_full_of_no_distinct_row_cycles {n p cutoff : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : BridgeFree (Before paths) cutoff) (largeCutoff : 7≤cutoff)
    (cycleFree : NoDistinctRowComparisonCyclesThrough paths (cutoff-4))
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) cutoff ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (paths i).length
  by_cases low : M≤8*max n p
  · exact regularization_list_frozen_low_mass paths simple free.halfFree (by omega) hn hp dense long low
  have high : 8*max n p≤M := (Nat.lt_of_not_ge low).le
  exact regularization_list_frozen_full_of_synchronized_kept_mass (a := 1) (b := 1) (retention := 8)
    paths simple free largeCutoff cycleFree hn hp ((Nat.mul_le_mul_left 8 (le_max_left _ _)).trans high)
    ((Nat.mul_le_mul_left 8 (le_max_right _ _)).trans high) (by decide) (by decide) le_rfl (by simp)
    (by dsimp only; norm_num)

/-- Distinct nonempty input has a distinct nonempty witness with the
same one-eighth retention and original caps. -/
theorem regularization_literal_frozen_full_of_no_distinct_row_cycles {n p cutoff : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (nonempty : ∀ i, paths i≠[]) (simple : ∀ i, (paths i).Nodup)
    (free : BridgeFree (Before paths) cutoff) (largeCutoff : 7≤cutoff)
    (cycleFree : NoDistinctRowComparisonCyclesThrough paths (cutoff-4))
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[]) ∧ (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) cutoff ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (half := false) (k := cutoff) (retention := 8)
    paths distinct nonempty simple free (by omega) hn hp dense (by decide) fun long =>
      regularization_list_frozen_full_of_no_distinct_row_cycles paths simple free largeCutoff cycleFree hn hp dense long

/-- It suffices to erase at most two sevenths of the original incidences
to eliminate the short closed comparison chains on distinct rows. The witness
keeps one 232nd of the original mass and all four original caps. -/
theorem regularization_list_frozen_full_of_distinct_row_cycle_erasure {n p cutoff : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : BridgeFree (Before paths) cutoff) (largeCutoff : 7≤cutoff) (deleted : Finset (Fin p × Fin n))
    (cycleFree : NoDistinctRowComparisonCyclesThrough (erasePieceIncidences paths deleted) (cutoff-4))
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (cost : 7*(pieceIncidences paths univ ∩ deleted).card≤2*(∑ i, (paths i).length)) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) cutoff ∧
      M≤232*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (paths i).length
  by_cases low : M≤8*max n p
  · obtain ⟨v,vFit,q,qFit,clean,cleanSimple,cleanFree,keep,upper,caps⟩ :=
      regularization_list_frozen_low_mass paths simple free.halfFree (by omega) hn hp dense long low
    exact ⟨v,vFit,q,qFit,clean,cleanSimple,cleanFree,by omega,upper,caps⟩
  have room : 8*max n p≤M := (Nat.lt_of_not_ge low).le
  let kept := erasePieceIncidences paths deleted
  have sub (i : Fin p) := erasePieceIncidences_sublist paths deleted i
  have keptSimple (i : Fin p) := (sub i).nodup (simple i)
  have keptFree : BridgeFree (Before kept) cutoff := by
    intro k small
    exact ⟨fun bridge => (free small).false (bridge.mapPaths id Function.injective_id
      (fun i _ _ => listBefore_of_sublist (simple i) (sub i)))⟩
  have mass : (∑ i, (kept i).length)+(pieceIncidences paths univ ∩ deleted).card=M :=
    erasePieceIncidences_mass_add_loss simple univ deleted
  exact regularization_list_frozen_full_of_synchronized_kept_mass (a := 5) (b := 7) (retention := 232)
    kept keptSimple keptFree largeCutoff cycleFree hn hp ((Nat.mul_le_mul_left 8 (le_max_left _ _)).trans room)
    ((Nat.mul_le_mul_left 8 (le_max_right _ _)).trans room) (by decide) (by decide)
    (by omega) (by omega) (by dsimp only; norm_num)

/-- The same two-sevenths erasure condition gives a distinct nonempty
witness for literal input. -/
theorem regularization_literal_frozen_full_of_distinct_row_cycle_erasure {n p cutoff : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (nonempty : ∀ i, paths i≠[]) (simple : ∀ i, (paths i).Nodup)
    (free : BridgeFree (Before paths) cutoff) (largeCutoff : 7≤cutoff) (deleted : Finset (Fin p × Fin n))
    (cycleFree : NoDistinctRowComparisonCyclesThrough (erasePieceIncidences paths deleted) (cutoff-4))
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length)
    (cost : 7*(pieceIncidences paths univ ∩ deleted).card≤2*(∑ i, (paths i).length)) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[]) ∧ (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) cutoff ∧
      M≤232*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (half := false) (k := cutoff) (retention := 232)
    paths distinct nonempty simple free (by omega) hn hp dense (by decide) fun long =>
      regularization_list_frozen_full_of_distinct_row_cycle_erasure paths simple free largeCutoff deleted cycleFree hn hp dense long cost

end OnlineReachabilityPreservers
