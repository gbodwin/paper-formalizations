import OnlineReachabilityPreservers.CompatibleOutputPathCopies
import OnlineReachabilityPreservers.DensityRectanglePacking
import OnlineReachabilityPreservers.OutputAverageDistinctCleaning

/-! Factor-four output-average path cleaning by extracting incidences and repeating a fitting block. -/

namespace OnlineReachabilityPreservers

open Finset

/-- A factor-four incidence subset converts to a path witness on its
exact occupied vertex and row supports. -/
theorem factor_four_path_witness_on_occupied_support {n p k : ℕ} (half : Bool)
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths)
    (T : Finset (Fin p × Fin n)) (within : T ⊆ pieceIncidences paths univ)
    (rowCaps : ∀ a ∈ T.image Prod.fst,
      ((T.card:ℝ)/(T.image Prod.fst).card)/4 ≤ projectionFiberCard T Prod.fst a ∧
      (projectionFiberCard T Prod.fst a:ℝ) ≤ 4*((T.card:ℝ)/(T.image Prod.fst).card))
    (vertexCaps : ∀ b ∈ T.image Prod.snd,
      ((T.card:ℝ)/(T.image Prod.snd).card)/4 ≤ projectionFiberCard T Prod.snd b ∧
      (projectionFiberCard T Prod.snd b:ℝ) ≤ 4*((T.card:ℝ)/(T.image Prod.snd).card)) :
    ∃ clean : Fin (T.image Prod.fst).card → List (Fin (T.image Prod.snd).card),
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
  change ∃ clean : Fin B.card → List (Fin A.card), _
  rw [← Fintype.card_coe B,← Fintype.card_coe A]
  simpa only [mass] using listOutputAverageCaps_relabel restricted simple' half legal' caps

/-- The occupied supports fit the original budgets. -/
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
  obtain ⟨clean,cleanSimple,cleanLegal,mass,caps⟩ :=
    factor_four_path_witness_on_occupied_support half paths simple allowed T within rowCaps vertexCaps
  refine ⟨_,?_,_,?_,clean,cleanSimple,cleanLegal,mass,caps⟩
  · simpa only [Fintype.card_fin] using card_le_univ (T.image Prod.snd)
  · simpa only [Fintype.card_fin] using card_le_univ (T.image Prod.fst)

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

/-- Disjoint copies allow both mean bounds to replace an absolute
lower bound on the mass of the weakly capped region. -/
theorem exists_output_caps_from_weak_incidence_means {n p k M C : ℕ} (half : Bool)
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths) (T : Finset (Fin p × Fin n))
    (within : T ⊆ pieceIncidences paths univ) (present : T.Nonempty) (cpos : 0<C)
    (rowDensity : M*(T.image Prod.fst).card ≤ C*T.card*p)
    (vertexDensity : M*(T.image Prod.snd).card ≤ C*T.card*n) (massCeiling : T.card≤M)
    (weakRows : ProjectionWeakUniform T Prod.fst 64) (weakVertices : ProjectionWeakUniform T Prod.snd 64)
    (rowMean : 25600≤(T.card:ℝ)/(T.image Prod.fst).card)
    (vertexMean : 25600≤(T.card:ℝ)/(T.image Prod.snd).card) :
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M≤(1024*C)*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ listOutputAverageCaps clean := by
  classical
  let A := T.image Prod.fst
  let B := T.image Prod.snd
  have aPos : 0 < A.card := card_pos.mpr (present.image Prod.fst)
  have bPos : 0 < B.card := card_pos.mpr (present.image Prod.snd)
  have weakReal {U : Type} [DecidableEq U] (f : Fin p × Fin n → U) (pos : 0 < (T.image f).card)
      (weak : ProjectionWeakUniform T f 64) (a : U) :
      (projectionFiberCard T f a:ℝ) ≤ 64*((T.card:ℝ)/(T.image f).card) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (Nat.cast_pos.mpr pos)).mpr
    exact_mod_cast (show projectionFiberCard T f a * (T.image f).card ≤ 64*T.card by
      rw [Nat.mul_comm]; exact weak a)
  obtain ⟨R,_,V,_,kept,sub,populated,rFloor,vFloor,rCaps,vCaps⟩ :=
    exists_relative_cap_piece_in_residual T T A B present (Subset.refl _) (by omega)
      (fun e on => ⟨mem_image_of_mem Prod.fst on,mem_image_of_mem Prod.snd on⟩) rowMean vertexMean
      (fun a : Fin p => weakReal Prod.fst aPos weakRows a)
      (fun b : Fin n => weakReal Prod.snd bPos weakVertices b)
  have keptSub : kept ⊆ T := sub.trans (incidenceRectangle_subset _ _ _)
  have rowEq : kept.image Prod.fst = R := by
    apply le_antisymm _ (support_of_positive_fibers kept Prod.fst R populated (fun a on => (rCaps a on).1))
    rintro _ on
    obtain ⟨e,inside,rfl⟩ := mem_image.mp on
    exact (mem_incidenceRectangle.mp (sub inside)).2.1
  have vertexEq : kept.image Prod.snd = V := by
    apply le_antisymm _ (support_of_positive_fibers kept Prod.snd V populated (fun b on => (vCaps b on).1))
    rintro _ on
    obtain ⟨e,inside,rfl⟩ := mem_image.mp on
    exact (mem_incidenceRectangle.mp (sub inside)).2.2
  have relax (N x : ℕ) (lo : (4/15:ℝ)*(kept.card:ℝ)/N≤x)
      (hi : (x:ℝ)≤(15/4:ℝ)*((kept.card:ℝ)/N)) :
      ((kept.card:ℝ)/N)/4≤x ∧ (x:ℝ)≤4*((kept.card:ℝ)/N) := by
    rw [mul_div_assoc] at lo
    have nonneg : (0:ℝ)≤(kept.card:ℝ)/N := by positivity
    constructor <;> linarith
  have weakenRows (a : Fin p) (on : a ∈ kept.image Prod.fst) :
      ((kept.card:ℝ)/(kept.image Prod.fst).card)/4≤projectionFiberCard kept Prod.fst a ∧
      (projectionFiberCard kept Prod.fst a:ℝ)≤4*((kept.card:ℝ)/(kept.image Prod.fst).card) := by
    rw [rowEq] at on ⊢
    exact relax _ _ (rCaps a on).1 (rCaps a on).2
  have weakenVertices (a : Fin n) (on : a ∈ kept.image Prod.snd) :
      ((kept.card:ℝ)/(kept.image Prod.snd).card)/4≤projectionFiberCard kept Prod.snd a ∧
      (projectionFiberCard kept Prod.snd a:ℝ)≤4*((kept.card:ℝ)/(kept.image Prod.snd).card) := by
    rw [vertexEq] at on ⊢
    exact relax _ _ (vCaps a on).1 (vCaps a on).2
  obtain ⟨clean,cleanSimple,cleanLegal,mass,caps⟩ :=
    factor_four_path_witness_on_occupied_support half paths simple allowed kept (keptSub.trans within)
      weakenRows weakenVertices
  have floor {old new cap : ℕ} (oldPos : 0<old) (newPos : 0<new) (fits : M*old ≤ C*T.card*cap)
      (localFloor : (T.card:ℝ)/old/512 ≤ (kept.card:ℝ)/new) :
      M*new≤(512*C)*kept.card*cap := by
    have oldR : (0:ℝ)<old := Nat.cast_pos.mpr oldPos
    have newR : (0:ℝ)<new := Nat.cast_pos.mpr newPos
    rw [div_div] at localFloor
    have raw := (div_le_div_iff₀ (by positivity : (0:ℝ)<(old:ℝ)*512) newR).mp localFloor
    have rawNat : T.card*new≤kept.card*(old*512) := by exact_mod_cast raw
    apply Nat.le_of_mul_le_mul_right _ oldPos
    calc
      M*new*old = M*old*new := by ring
      _ ≤ C*T.card*cap*new := Nat.mul_le_mul_right _ fits
      _ = C*cap*(T.card*new) := by ring
      _ ≤ C*cap*(kept.card*(old*512)) := Nat.mul_le_mul_left _ rawNat
      _ = _ := by ring
  have rowRoom : (kept.image Prod.fst).card≤p := by simpa [Fintype.card_fin] using card_le_univ (kept.image Prod.fst)
  have vertexRoom : (kept.image Prod.snd).card≤n := by simpa [Fintype.card_fin] using card_le_univ (kept.image Prod.snd)
  have rowPos : 0<(kept.image Prod.fst).card := card_pos.mpr (populated.image Prod.fst)
  have vertexPos : 0<(kept.image Prod.snd).card := card_pos.mpr (populated.image Prod.snd)
  rw [← rowEq] at rFloor
  rw [← vertexEq] at vFloor
  have copyMass : 0 < ∑ i, (clean i).length := mass.symm ▸ card_pos.mpr populated
  have copyFit : (∑ i, (clean i).length) ≤ M := mass.symm ▸ (card_le_card keptSub).trans massCeiling
  have vDensity : M*(kept.image Prod.snd).card ≤ (512*C)*(∑ i, (clean i).length)*n :=
    mass.symm ▸ floor bPos vertexPos vertexDensity vFloor
  have rDensity : M*(kept.image Prod.fst).card ≤ (512*C)*(∑ i, (clean i).length)*p :=
    mass.symm ▸ floor aPos rowPos rowDensity rFloor
  obtain ⟨v,hv,q,hq,copied,copiedSimple,copiedLegal,retained,under,caps',_⟩ :=
    exists_output_caps_from_compatible_path_block clean cleanSimple cleanLegal caps vertexPos rowPos
      (Nat.mul_pos (by decide) cpos) vertexRoom rowRoom copyMass copyFit vDensity rDensity
  exact ⟨v,hv,q,hq,copied,copiedSimple,copiedLegal,by simpa only [← Nat.mul_assoc] using retained,under,caps'⟩

/-- One density-maximizing piece suffices when disjoint copies are
allowed. A weakly capped input region of mass `T.card` containing at
least `M/C` incidences gives `M/(1024*C)` retention in the original budgets. -/
theorem exists_output_caps_from_weak_incidence_region {n p k M C : ℕ} (half : Bool)
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths) (T : Finset (Fin p × Fin n))
    (within : T ⊆ pieceIncidences paths univ) (present : T.Nonempty) (cpos : 0<C)
    (massFloor : M≤C*T.card) (massCeiling : T.card≤M)
    (weakRows : ProjectionWeakUniform T Prod.fst 64) (weakVertices : ProjectionWeakUniform T Prod.snd 64)
    (rowMean : 25600≤(T.card:ℝ)/(T.image Prod.fst).card)
    (vertexMean : 25600≤(T.card:ℝ)/(T.image Prod.snd).card) :
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M≤(1024*C)*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ listOutputAverageCaps clean := by
  have fitsN : (T.image Prod.snd).card ≤ n := by simpa using card_le_univ (T.image Prod.snd)
  have fitsP : (T.image Prod.fst).card ≤ p := by simpa using card_le_univ (T.image Prod.fst)
  exact exists_output_caps_from_weak_incidence_means half paths simple allowed T within present cpos
    (Nat.mul_le_mul massFloor fitsP) (Nat.mul_le_mul massFloor fitsN) massCeiling
    weakRows weakVertices rowMean vertexMean

/-- Factor-four caps at the output means through any given cutoff,
with logarithmic-square loss in the indexed convention. -/
theorem regularization_list_output_average_factor_four_copies {n p k : ℕ} (half : Bool)
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths) (positive : 0 < ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ (102400*(Nat.log 2 M+1)^2)*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  classical
  let S := pieceIncidences paths univ
  let M := ∑ i, (paths i).length
  let factor := 102400*(Nat.log 2 M+1)^2
  have equal : S.card = M := pieceIncidences_card simple univ
  have present : S.Nonempty := card_pos.mp (equal.symm ▸ positive)
  obtain ⟨⟨i,v⟩,_⟩ := present
  have nPos : 1 ≤ n := Nat.zero_lt_of_lt v.isLt
  have pPos : 1 ≤ p := Nat.zero_lt_of_lt i.isLt
  have factorPos : 0 < factor := by dsimp [factor]; positivity
  have fromFull {n' p' : ℕ} {clean : Fin p' → List (Fin n')} (free : BridgeFree (Before clean) k) :
      localOrderAdmissible half k clean := by cases half; exacts [free,free.halfFree]
  have alternatives :
      M≤factor*(S.image Prod.fst).card ∨ M≤factor*(S.image Prod.snd).card ∨
      ∃ a≤n, ∃ b≤p, ∃ clean : Fin b → List (Fin a),
        (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
        M≤factor*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ listOutputAverageCaps clean := by
    let C := 4*(Nat.log 2 M+1)^2
    have Cpos : 0<C := by dsimp [C]; positivity
    have Spos : S.Nonempty := card_pos.mp (equal.symm ▸ positive)
    obtain ⟨T,sub,regionRetention,weakRows,weakVertices⟩ :=
      exists_two_projection_weak_uniform_subset S Spos Prod.fst Prod.snd
    have floor : M≤C*T.card := by simpa only [equal,C] using regionRetention
    have Tpos : T.Nonempty := by
      by_contra! empty
      simp [empty] at floor
      omega
    have regionFit : T.card≤M := (card_le_card sub).trans_eq equal
    have smallMean {U : Type} [DecidableEq U] (f : Fin p × Fin n → U)
        (small : (T.card:ℝ)/(T.image f).card < 25600) : M≤factor*(S.image f).card := by
      simpa only [equal,factor] using mass_le_of_small_restricted_mean f sub Tpos regionRetention small
    by_cases largeRows : 25600≤(T.card:ℝ)/(T.image Prod.fst).card
    · by_cases largeVertices : 25600≤(T.card:ℝ)/(T.image Prod.snd).card
      · obtain ⟨a,ha,b,hb,clean,simple',free,retained,under,caps⟩ :=
          exists_output_caps_from_weak_incidence_region half paths simple allowed T sub Tpos Cpos floor regionFit
            weakRows weakVertices largeRows largeVertices
        have dominates : 1024*C≤factor := by
          dsimp [factor,C]
          rw [← Nat.mul_assoc]
          exact Nat.mul_le_mul_right _ (by decide)
        exact Or.inr (Or.inr ⟨a,ha,b,hb,clean,simple',free,
          retained.trans (Nat.mul_le_mul_right _ dominates),under,caps⟩)
      · exact Or.inr (Or.inl (smallMean (U := Fin n) Prod.snd (lt_of_not_ge largeVertices)))
    · exact Or.inl (smallMean (U := Fin p) Prod.fst (lt_of_not_ge largeRows))
  rcases alternatives with rowBound | vertexBound | answer
  · let q := min p M
    let rows (_ : Fin q) : List (Fin 1) := [0]
    have fits : M ≤ factor*q := mass_bound_at_min factorPos
      (rowBound.trans (Nat.mul_le_mul_left _ (by simpa using card_le_univ (S.image Prod.fst))))
    have simple' (i : Fin q) : (rows i).Nodup := by simp [rows]
    have free : BridgeFree (Before rows) k := fun _ _ => ⟨fun b => listBefore_ne b.riverStep (Subsingleton.elim _ _)⟩
    have degrees (v : Fin 1) : (occurrences (fun i => (rows i).toFinset) v).card = q := by
      have hit : v = 0 := Subsingleton.elim _ _
      rw [hit]
      simp [occurrences,rows]
    have mass : ∑ i, (rows i).length = q := by simp [rows]
    exact ⟨1,nPos,q,min_le_left _ _,rows,simple',fromFull free,mass.symm ▸ fits,
      mass.symm ▸ min_le_right _ _,outputAverageCaps_of_uniform (l := 1) rows simple' degrees (by simp [rows])⟩
  ·
    let q := min n M
    have fits : M ≤ factor*q := mass_bound_at_min factorPos
      (vertexBound.trans (Nat.mul_le_mul_left _ (by simpa using card_le_univ (S.image Prod.snd))))
    obtain ⟨simple',free,mass,caps⟩ := spanningRowFamily_spec q k
    exact ⟨q,min_le_left _ _,1,pPos,spanningRowFamily q,simple',fromFull free,mass.symm ▸ fits,
      mass.symm ▸ min_le_right _ _,caps⟩
  · exact answer

theorem regularization_list_output_average_factor_four_polylogarithmic {n p k : ℕ} (half : Bool)
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths) (positive : 0 < ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ (2^35*(Nat.log 2 M+1)^2)*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨a,ha,b,hb,clean,valid,free,retained,under,caps⟩ :=
    regularization_list_output_average_factor_four_copies half paths simple allowed positive
  refine ⟨a,ha,b,hb,clean,valid,free,retained.trans ?_,under,caps⟩
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 102400≤2^35))

/-- Distinct nonempty output rows obtained using the same cutoff and
four output-average caps with logarithmic-square loss. -/
theorem regularization_literal_output_average_factor_four_copies {n p k : ℕ} (half : Bool)
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (present : ∀ i, paths i ≠ []) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths) (two : 2 ≤ k) (hn : 0 < n) (hp : 0 < p) :
    let M := ∑ i, (paths i).length
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧ (∀ i, (clean i).Nodup) ∧
      localOrderAdmissible half k clean ∧
      M ≤ (18*(102400*(Nat.log 2 M+1)^2))*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  let M := ∑ i, (paths i).length
  by_cases dense : n ≤ M
  · exact regularization_list_output_average_distinct_of_indexed_with_retention paths distinct present simple
      allowed two hn hp dense
      (fun _ => regularization_list_output_average_factor_four_copies half paths simple allowed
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
    have retained : M ≤ (18*(102400*(Nat.log 2 M+1)^2))*M :=
      Nat.le_mul_of_pos_left _ (by positivity)
    exact ⟨M,(lt_of_not_ge dense).le,1,hp,spanningRowFamily M,
      fun _ _ _ => Subsingleton.elim _ _,rowPresent,simple',legal,
      mass.symm ▸ retained,mass.le,caps⟩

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
  obtain ⟨a,ha,b,hb,clean,distinct',nonempty,valid,free,retained,under,caps⟩ :=
    regularization_literal_output_average_factor_four_copies half paths distinct present simple allowed two hn hp
  refine ⟨a,ha,b,hb,clean,distinct',nonempty,valid,free,retained.trans ?_,under,caps⟩
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 18 (Nat.mul_le_mul_right _ (by decide : 102400≤2^35)))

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
