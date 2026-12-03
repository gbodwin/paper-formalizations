import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import OnlineReachabilityPreservers.HalfSixCoreOutputAverage
import OnlineReachabilityPreservers.IncidenceGirthCleaning
import OnlineReachabilityPreservers.CompatibleOutputPathCopies

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

noncomputable local instance {n p : ℕ} (paths : Fin p → List (Fin n)) :
    Fintype (pathIncidenceGraph paths).ConnectedComponent := by
  classical
  exact inferInstance

/-- The row indices in an incidence component. -/
noncomputable def incidenceComponentRows {n p : ℕ} (paths : Fin p → List (Fin n))
    (c : (pathIncidenceGraph paths).ConnectedComponent) : Finset (Fin p) := by
  classical
  exact univ.filter (fun i => (pathIncidenceGraph paths).connectedComponentMk (.inl i) = c)

/-- The vertex labels in an incidence component. -/
noncomputable def incidenceComponentVertices {n p : ℕ} (paths : Fin p → List (Fin n))
    (c : (pathIncidenceGraph paths).ConnectedComponent) : Finset (Fin n) := by
  classical
  exact univ.filter (fun v => (pathIncidenceGraph paths).connectedComponentMk (.inr v) = c)

theorem mem_incidenceComponentRows {n p : ℕ} {paths : Fin p → List (Fin n)}
    {c : (pathIncidenceGraph paths).ConnectedComponent} {i : Fin p} :
    i ∈ incidenceComponentRows paths c ↔ (Sum.inl i : Fin p ⊕ Fin n) ∈ c.supp := by
  classical
  simp [incidenceComponentRows, SimpleGraph.ConnectedComponent.mem_supp_iff]

theorem mem_incidenceComponentVertices {n p : ℕ} {paths : Fin p → List (Fin n)}
    {c : (pathIncidenceGraph paths).ConnectedComponent} {v : Fin n} :
    v ∈ incidenceComponentVertices paths c ↔ (Sum.inr v : Fin p ⊕ Fin n) ∈ c.supp := by
  classical
  simp [incidenceComponentVertices, SimpleGraph.ConnectedComponent.mem_supp_iff]

/-- A component contains the whole of each of its rows. -/
theorem incidenceComponentRows_vertices {n p : ℕ} {paths : Fin p → List (Fin n)}
    {c : (pathIncidenceGraph paths).ConnectedComponent} {i : Fin p}
    (row : i ∈ incidenceComponentRows paths c) {v : Fin n} (on : v ∈ paths i) :
    v ∈ incidenceComponentVertices paths c :=
  mem_incidenceComponentVertices.mpr
    (c.mem_supp_of_adj_mem_supp (mem_incidenceComponentRows.mp row) on)

noncomputable def incidenceComponentPaths {n p : ℕ} (paths : Fin p → List (Fin n))
    (c : (pathIncidenceGraph paths).ConnectedComponent) :
    incidenceComponentRows paths c → List (incidenceComponentVertices paths c) :=
  restrictListPaths paths (incidenceComponentVertices paths c) (incidenceComponentRows paths c)

theorem incidenceComponentPaths_length {n p : ℕ} (paths : Fin p → List (Fin n))
    (c : (pathIncidenceGraph paths).ConnectedComponent) (i : incidenceComponentRows paths c) :
    (incidenceComponentPaths paths c i).length = (paths i.val).length := by
  classical
  have projected := restrictListPath_map (paths i.val) (incidenceComponentVertices paths c)
  rw [List.filter_eq_self.mpr (fun _ on => decide_eq_true (incidenceComponentRows_vertices i.property on))]
    at projected
  simpa only [incidenceComponentPaths, restrictListPaths, List.length_map] using
    congrArg List.length projected

private def incidenceComponentSupportEquiv {n p : ℕ} (paths : Fin p → List (Fin n))
    (c : (pathIncidenceGraph paths).ConnectedComponent) :
    c.supp ≃ (incidenceComponentRows paths c ⊕ incidenceComponentVertices paths c) :=
  Equiv.subtypeSum.trans (Equiv.sumCongr
    (Equiv.subtypeEquivRight (fun _ => mem_incidenceComponentRows.symm))
    (Equiv.subtypeEquivRight (fun _ => mem_incidenceComponentVertices.symm)))

/-- The incidence graph of the extracted rows is exactly the original
connected component. -/
theorem incidenceComponentPaths_connected {n p : ℕ} (paths : Fin p → List (Fin n))
    (c : (pathIncidenceGraph paths).ConnectedComponent) :
    (pathIncidenceGraph (incidenceComponentPaths paths c)).Connected := by
  let toComponent : pathIncidenceGraph (incidenceComponentPaths paths c) ≃g c.toSimpleGraph :=
    { toEquiv := (incidenceComponentSupportEquiv paths c).symm
      map_rel_iff' := by
        rintro (i|v) (j|w)
        · rfl
        · change w.val ∈ paths i.val ↔ w ∈ incidenceComponentPaths paths c i
          exact mem_restrictListPath.symm
        · change v.val ∈ paths j.val ↔ v ∈ incidenceComponentPaths paths c j
          exact mem_restrictListPath.symm
        · rfl }
  exact toComponent.connected_iff.mpr c.connected_toSimpleGraph

/-- Components partition the two budgets and the original mass. -/
theorem incidenceComponentPaths_sums {n p : ℕ} (paths : Fin p → List (Fin n)) :
    (∑ c, (incidenceComponentVertices paths c).card) = n ∧
      (∑ c, (incidenceComponentRows paths c).card) = p ∧
      (∑ c, ∑ i, (incidenceComponentPaths paths c i).length) = ∑ i, (paths i).length := by
  classical
  refine ⟨?_,?_,?_⟩
  · simpa [incidenceComponentVertices] using
      sum_card_fiberwise_eq_card_filter univ univ
        (fun v : Fin n => (pathIncidenceGraph paths).connectedComponentMk (.inr v))
  · simpa [incidenceComponentRows] using
      sum_card_fiberwise_eq_card_filter univ univ
        (fun i : Fin p => (pathIncidenceGraph paths).connectedComponentMk (.inl i))
  · simp only [incidenceComponentPaths_length]
    calc
      _ = ∑ c, ∑ i ∈ incidenceComponentRows paths c, (paths i).length := by
        apply sum_congr rfl
        intro c _
        exact sum_attach (incidenceComponentRows paths c) (fun i => (paths i).length)
      _ = _ := by
        simpa [incidenceComponentRows] using sum_fiberwise_eq_sum_filter univ univ
          (fun i : Fin p => (pathIncidenceGraph paths).connectedComponentMk (.inl i))
          (fun i : Fin p => (paths i).length)

/-- Leaflessness passes to each connected component, whose rows keep
all the vertices incident in the original support. -/
theorem incidenceComponentPaths_hasNeighbors {n p : ℕ} {paths : Fin p → List (Fin n)}
    (core : HasIncidenceNeighbors (pieceIncidences paths univ))
    (c : (pathIncidenceGraph paths).ConnectedComponent) :
    HasIncidenceNeighbors (pieceIncidences (incidenceComponentPaths paths c) univ) := by
  rintro ⟨i,v⟩ on
  have original : v.val ∈ paths i.val := mem_restrictListPath.mp (mem_pieceIncidences.mp on).2
  have occupied : (i.val,v.val) ∈ pieceIncidences paths univ := mem_pieceIncidences.mpr ⟨mem_univ _,original⟩
  obtain ⟨⟨w,neW,onW⟩,⟨j,neJ,onJ⟩⟩ := core _ occupied
  have wPresent := (mem_pieceIncidences.mp onW).2
  have jPresent := (mem_pieceIncidences.mp onJ).2
  let newVertex : incidenceComponentVertices paths c :=
    ⟨w,incidenceComponentRows_vertices i.property wPresent⟩
  have sameComponent : (Sum.inl j : Fin p ⊕ Fin n) ∈ c.supp :=
    c.mem_supp_of_adj_mem_supp (mem_incidenceComponentVertices.mp v.property) jPresent
  let newRow : incidenceComponentRows paths c := ⟨j,mem_incidenceComponentRows.mpr sameComponent⟩
  exact ⟨⟨newVertex,fun same => neW (congrArg Subtype.val same),
      mem_pieceIncidences.mpr ⟨mem_univ _,mem_restrictListPath.mpr wPresent⟩⟩,
    ⟨newRow,fun same => neJ (congrArg Subtype.val same),
      mem_pieceIncidences.mpr ⟨mem_univ _,mem_restrictListPath.mpr jPresent⟩⟩⟩

private theorem relabelListPathsFin_mem {V I : Type*}
    [LinearOrder V] [Fintype V] [LinearOrder I] [Fintype I] (rows : I → List V)
    (i : Fin (Fintype.card I)) (v : Fin (Fintype.card V)) :
    v ∈ relabelListPathsFin rows i ↔
      (Fintype.orderIsoFinOfCardEq V rfl) v ∈ rows ((Fintype.orderIsoFinOfCardEq I rfl) i) := by
  let e : Fin (Fintype.card V) ≃o V := Fintype.orderIsoFinOfCardEq V rfl
  unfold relabelListPathsFin
  constructor
  · intro on
    obtain ⟨u,here,same⟩ := List.mem_map.mp on
    change e.symm u = v at same
    have eq : u = e v := by simpa only [OrderIso.apply_symm_apply] using congrArg e same
    exact eq ▸ here
  · intro on
    exact List.mem_map.mpr ⟨_,on,e.symm_apply_apply v⟩

theorem pathIncidenceGraph_relabelListPathsFin_connected {I V : Type*}
    [LinearOrder I] [Fintype I] [LinearOrder V] [Fintype V]
    {paths : I → List V} (connected : (pathIncidenceGraph paths).Connected) :
    (pathIncidenceGraph (relabelListPathsFin paths)).Connected := by
  let eI : Fin (Fintype.card I) ≃o I := Fintype.orderIsoFinOfCardEq I rfl
  let eV : Fin (Fintype.card V) ≃o V := Fintype.orderIsoFinOfCardEq V rfl
  let iso : pathIncidenceGraph (relabelListPathsFin paths) ≃g pathIncidenceGraph paths :=
    { toEquiv := Equiv.sumCongr eI.toEquiv eV.toEquiv
      map_rel_iff' := by
        rintro (i|v) (j|w)
        · rfl
        · exact (relabelListPathsFin_mem paths i w).symm
        · exact (relabelListPathsFin_mem paths j v).symm
        · rfl }
  exact iso.connected_iff.mpr connected

theorem relabelListPathsFin_hasNeighbors {I V : Type*}
    [LinearOrder I] [Fintype I] [LinearOrder V] [Fintype V]
    {paths : I → List V} (core : HasIncidenceNeighbors (pieceIncidences paths univ)) :
    HasIncidenceNeighbors (pieceIncidences (relabelListPathsFin paths) univ) := by
  let eI : Fin (Fintype.card I) ≃o I := Fintype.orderIsoFinOfCardEq I rfl
  let eV : Fin (Fintype.card V) ≃o V := Fintype.orderIsoFinOfCardEq V rfl
  rintro ⟨i,v⟩ on
  have original : (eI i,eV v) ∈ pieceIncidences paths univ := mem_pieceIncidences.mpr
    ⟨mem_univ _,(relabelListPathsFin_mem paths i v).mp (mem_pieceIncidences.mp on).2⟩
  obtain ⟨⟨w,diffW,onW⟩,⟨j,diffJ,onJ⟩⟩ := core _ original
  refine ⟨⟨eV.symm w, ?_,mem_pieceIncidences.mpr ⟨mem_univ _,?_⟩⟩,
    ⟨eI.symm j,?_,mem_pieceIncidences.mpr ⟨mem_univ _,?_⟩⟩⟩
  · intro same
    apply diffW
    exact (eV.apply_symm_apply w).symm.trans (congrArg eV same)
  · apply (relabelListPathsFin_mem paths i (eV.symm w)).mpr
    change eV (eV.symm w) ∈ paths (eI i)
    rw [eV.apply_symm_apply]
    exact (mem_pieceIncidences.mp onW).2
  · intro same
    apply diffJ
    exact (eI.apply_symm_apply j).symm.trans (congrArg eI same)
  · apply (relabelListPathsFin_mem paths (eI.symm j) v).mpr
    change eV v ∈ paths (eI (eI.symm j))
    rw [eI.apply_symm_apply]
    exact (mem_pieceIncidences.mp onJ).2

private theorem positive_list_mass_dimensions {n p : ℕ} {paths : Fin p → List (Fin n)}
    (positive : 0 < ∑ i, (paths i).length) : 0 < n ∧ 0 < p := by
  constructor
  · by_contra! zero
    have nZero : n = 0 := by omega
    subst n
    have empty (i : Fin p) : paths i = [] := by
      cases paths i with
      | nil => rfl
      | cons a _ => exact Fin.elim0 a
    simp [empty] at positive
  · by_contra! zero
    have pZero : p = 0 := by omega
    subst p
    simp at positive

/-- Some connected component of a nonempty incidence core has both
means at least one quarter of the corresponding ambient means. -/
theorem exists_compatible_connected_half_six_core {n p : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6)
    (core : HasIncidenceNeighbors (pieceIncidences paths univ))
    (positive : 0 < ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ rows : Fin q → List (Fin v),
      (∀ i, (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 6 ∧
      HasIncidenceNeighbors (pieceIncidences rows univ) ∧ (pathIncidenceGraph rows).Connected ∧
      let m := ∑ i, (rows i).length
      0 < m ∧ m ≤ M ∧ M * v ≤ 4 * m * n ∧ M * q ≤ 4 * m * p := by
  classical
  let M := ∑ i, (paths i).length
  let rows (c : (pathIncidenceGraph paths).ConnectedComponent) := (incidenceComponentRows paths c).card
  let vertices (c : (pathIncidenceGraph paths).ConnectedComponent) := (incidenceComponentVertices paths c).card
  let mass (c : (pathIncidenceGraph paths).ConnectedComponent) := ∑ i, (incidenceComponentPaths paths c i).length
  obtain ⟨hn,hp⟩ := positive_list_mass_dimensions positive
  obtain ⟨verticesSum,rowsSum,massSum⟩ := incidenceComponentPaths_sums paths
  change (∑ c, vertices c) = n at verticesSum
  change (∑ c, rows c) = p at rowsSum
  change (∑ c, mass c) = M at massSum
  obtain ⟨c,cPositive,vertexMean,rowMean⟩ :=
    exists_compatible_path_block_of_support_sums (C := 1) hn hp positive vertices rows mass
      verticesSum.le rowsSum.le (by rw [one_mul,massSum])
  let A := incidenceComponentVertices paths c
  let B := incidenceComponentRows paths c
  let chosen := incidenceComponentPaths paths c
  have chosenSimple (i : B) : (chosen i).Nodup :=
    restrictListPath_nodup (simple i.val) A
  have chosenFree : HalfBridgeFree (Before chosen) 6 := restrictListPaths_halfFree simple free A B
  let clean := relabelListPathsFin chosen
  obtain ⟨cleanSimple,cleanFree,cleanMass,_,_⟩ :=
    relabelListPathsFin_spec chosen chosenSimple (half := true) (k := 6) chosenFree
  have nFit : Fintype.card A ≤ n := by
    rw [Fintype.card_coe]
    exact (Finset.single_le_sum (f := vertices) (fun _ _ => Nat.zero_le _) (mem_univ c)).trans verticesSum.le
  have pFit : Fintype.card B ≤ p := by
    rw [Fintype.card_coe]
    exact (Finset.single_le_sum (f := rows) (fun _ _ => Nat.zero_le _) (mem_univ c)).trans rowsSum.le
  have upper : mass c ≤ M := by
    rw [← massSum]
    exact Finset.single_le_sum (f := mass) (fun _ _ => Nat.zero_le _) (mem_univ c)
  refine ⟨Fintype.card A,nFit,Fintype.card B,pFit,clean,cleanSimple,cleanFree,
    relabelListPathsFin_hasNeighbors (incidenceComponentPaths_hasNeighbors core c),
    pathIncidenceGraph_relabelListPathsFin_connected (incidenceComponentPaths_connected paths c),?_⟩
  change (∑ i, (clean i).length) = mass c at cleanMass
  rw [cleanMass]
  exact ⟨cPositive,upper,by simpa only [Fintype.card_coe, mul_one] using vertexMean,
    by simpa only [Fintype.card_coe, mul_one] using rowMean⟩

/-- The output-average bound on dense connected incidence cores,
uniform over positive row and vertex budgets. -/
def ConnectedDenseIncidenceCoreHalfSixOutputBound (K : ℕ) : Prop :=
  ∀ n p : ℕ, 0 < n → 0 < p → ∀ paths : Fin p → List (Fin n),
    (∀ i, (paths i).Nodup) → HalfBridgeFree (Before paths) 6 →
    HasIncidenceNeighbors (pieceIncidences paths univ) → (pathIncidenceGraph paths).Connected →
    97 * max n p < ∑ i, (paths i).length →
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      (∑ i, (paths i).length) ≤ K * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ (∑ i, (paths i).length) ∧ listOutputAverageCaps clean

private theorem compatible_component_dense {M m small ambient : ℕ}
    (smallPos : 0 < small) (dense : 390 * ambient < M)
    (mean : M * small ≤ 4 * m * ambient) : 97 * small < m := by
  have compare : (4 * (97 * small)) * ambient < (4 * m) * ambient := calc
    _ = (388 * ambient) * small := by ring
    _ ≤ (390 * ambient) * small := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    _ < M * small := Nat.mul_lt_mul_of_pos_right dense smallPos
    _ ≤ _ := mean
  have scaled := Nat.lt_of_mul_lt_mul_right compare
  omega

private theorem compatible_output_mean {M size outSize m outMass K ambient : ℕ}
    (fits : outSize ≤ size) (mean : M * size ≤ 4 * m * ambient) (retained : m ≤ K * outMass) :
    M * outSize ≤ (4 * K) * outMass * ambient := calc
  _ ≤ M * size := Nat.mul_le_mul_left _ fits
  _ ≤ 4 * m * ambient := mean
  _ ≤ _ := by
    rw [Nat.mul_assoc 4 K outMass]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ retained)

/-- Select a compatible connected component, clean it, and replicate its
output within all three budgets. -/
theorem denseIncidenceCoreHalfSixOutputBound_of_connected {n p K : ℕ}
    (onComponent : ConnectedDenseIncidenceCoreHalfSixOutputBound K) :
    DenseIncidenceCoreHalfSixOutputBound n p (8 * K) := by
  intro paths simple free core dense
  let M := ∑ i, (paths i).length
  have positive : 0 < M := by omega
  obtain ⟨hn,hp⟩ := positive_list_mass_dimensions positive
  obtain ⟨v,vFit,q,qFit,rows,rowSimple,rowFree,rowCore,rowConnected,mPositive,mUpper,vMean,qMean⟩ :=
    exists_compatible_connected_half_six_core paths simple free core positive
  let m := ∑ i, (rows i).length
  obtain ⟨hv,hq⟩ := positive_list_mass_dimensions mPositive
  have nDense := (Nat.mul_le_mul_left 390 (le_max_left n p)).trans_lt dense
  have pDense := (Nat.mul_le_mul_left 390 (le_max_right n p)).trans_lt dense
  have vDense : 97 * v < m := compatible_component_dense hv nDense vMean
  have qDense : 97 * q < m := compatible_component_dense hq pDense qMean
  have denseComponent : 97 * max v q < m := by
    rw [mul_max]
    exact max_lt vDense qDense
  obtain ⟨v',v'Fit,q',q'Fit,clean,cleanSimple,cleanFree,retained,cleanUpper,caps⟩ :=
    onComponent v q hv hq rows rowSimple rowFree rowCore rowConnected denseComponent
  let X := ∑ i, (clean i).length
  have nonzero : 0 < X := by
    by_contra! zero
    have no : X = 0 := by omega
    change m ≤ K * X at retained
    rw [no, Nat.mul_zero] at retained
    exact (Nat.not_lt_of_ge retained) mPositive
  have kPos : 0 < K := by
    by_contra! zero
    have no : K = 0 := by omega
    rw [no, Nat.zero_mul] at retained
    exact (Nat.not_lt_of_ge retained) mPositive
  obtain ⟨hv',hq'⟩ := positive_list_mass_dimensions nonzero
  obtain ⟨v'',v''Fit,q'',q''Fit,out,outSimple,outFree,lower,upper,outCaps,_⟩ :=
    exists_output_caps_from_compatible_path_block (half := true) (C := 4*K)
      clean cleanSimple cleanFree caps hv' hq' (Nat.mul_pos (by decide) kPos)
      (v'Fit.trans vFit) (q'Fit.trans qFit) nonzero (cleanUpper.trans mUpper)
      (compatible_output_mean v'Fit vMean retained) (compatible_output_mean q'Fit qMean retained)
  exact ⟨v'',v''Fit,q'',q''Fit,out,outSimple,outFree,
    by simpa only [← Nat.mul_assoc] using lower,upper,outCaps⟩

end OnlineReachabilityPreservers
