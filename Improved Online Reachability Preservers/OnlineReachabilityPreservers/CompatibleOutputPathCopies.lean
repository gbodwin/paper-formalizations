import OnlineReachabilityPreservers.ExtremalCopyBounds

/-! Constant retention from disjoint copies of a block with sufficiently high means. -/

namespace OnlineReachabilityPreservers

open Finset

/-- Disjoint identical copies preserve both output averages, every local degree
and row length, and the supplied bridge exclusion. -/
theorem exists_disjoint_list_copies_output_caps {n p k t : ℕ} {half : Bool}
    (paths : Fin p → List (Fin n)) (ht : 0 < t)
    (simple : ∀ i, (paths i).Nodup) (allowed : localOrderAdmissible half k paths)
    (caps : listOutputAverageCaps paths) :
    ∃ clean : Fin (t*p) → List (Fin (t*n)),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      (∑ i, (clean i).length) = t*(∑ i, (paths i).length) ∧ listOutputAverageCaps clean ∧
      (Function.Injective paths → (∀ i, paths i≠[]) →
        Function.Injective clean ∧ ∀ i, clean i≠[]) := by
  let copies (_ : Fin t) := paths
  let family := disjointListFamilies copies
  have copyCard (size : ℕ) : Fintype.card (Fin size ×ₗ Fin t) = t*size := by
    rw [← Fintype.card_congr (toLex : Fin size × Fin t ≃ Fin size ×ₗ Fin t), Fintype.card_prod]
    simp only [Fintype.card_fin,Nat.mul_comm]
  let K : ℕ := ∑ i, (paths i).length
  have familyMass : (∑ i, (family i).length)=t*K := by
    rw [disjointListFamilies_mass]
    simp [copies,K]
  have repeatAverage (size : ℕ) : ((t*K : ℕ) : ℝ) / ((t*size : ℕ) : ℝ) = (K : ℝ) / size := by
    simp only [Nat.cast_mul]
    exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr ht.ne')
  have familyCaps : listOutputAverageCaps family := by
    unfold listOutputAverageCaps at caps ⊢
    simp only [familyMass,copyCard,repeatAverage]
    exact ⟨fun v => by
      rw [disjointListFamilies_degree]
      simpa only [K,copies,Fintype.card_fin] using caps.1 (ofLex v).1,
      fun i => by simpa only [family,disjointListFamilies,copies,List.length_map,K,Fintype.card_fin] using caps.2 (ofLex i).1⟩
  let clean := relabelListPathsFin family
  obtain ⟨cleanSimple,legal,mass,cleanCaps⟩ := relabelListPathsFin_spec_with_caps family
    (disjointListFamilies_simple copies (fun _ => simple)) half
    (disjointListFamilies_admissible copies (fun _ => simple) (fun _ => allowed)) familyCaps
  rw [familyMass] at mass
  rw [← copyCard n,← copyCard p]
  refine ⟨clean,cleanSimple,legal,mass,cleanCaps,?_⟩
  intro distinct nonempty
  let vIso : Fin (Fintype.card (Fin n ×ₗ Fin t)) ≃o (Fin n ×ₗ Fin t) :=
    Fintype.orderIsoFinOfCardEq _ rfl
  let iIso : Fin (Fintype.card (Fin p ×ₗ Fin t)) ≃o (Fin p ×ₗ Fin t) :=
    Fintype.orderIsoFinOfCardEq _ rfl
  have recoverRow (i) : (clean i).map vIso = family (iIso i) := by
    change ((family (iIso i)).map vIso.symm).map vIso = _
    rw [List.map_map,show vIso ∘ vIso.symm = id from funext vIso.apply_symm_apply,List.map_id_fun]
    rfl
  have untag (i : Fin p ×ₗ Fin t) :
      (family i).map (fun v => (ofLex v).1) = paths (ofLex i).1 := by
    simp [family,disjointListFamilies,copies,List.map_map,Function.comp_def]
  have color {i : Fin p ×ₗ Fin t} {v : Fin n ×ₗ Fin t} (member : v∈family i) :
      (ofLex v).2=(ofLex i).2 := by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp member
    rfl
  have nonemptyFamily (i : Fin p ×ₗ Fin t) : family i≠[] := by
    simpa [family,disjointListFamilies,copies] using nonempty (ofLex i).1
  refine ⟨?_,fun i empty => nonemptyFamily (iIso i) (by rw [← recoverRow i,empty]; rfl)⟩
  intro i j eq
  have same : family (iIso i)=family (iIso j) := by rw [← recoverRow,← recoverRow,eq]
  obtain ⟨v,on⟩ := List.exists_mem_of_ne_nil _ (nonemptyFamily (iIso i))
  have sameTag := (color on).symm.trans (color (same ▸ on))
  have samePath := congrArg (List.map (fun v : Fin n ×ₗ Fin t => (ofLex v).1)) same
  rw [untag,untag] at samePath
  exact iIso.injective (ofLex.injective (Prod.ext (distinct samePath) sameTag))

/-- If a factor-four witness fits the budgets and each of its means is
at least one `C`th of the corresponding target mean, disjoint repetition
retains at least one `2*C`th of the target mass. -/
theorem exists_output_caps_from_compatible_path_block {n₀ p₀ n p M C k : ℕ} {half : Bool}
    (paths : Fin p₀ → List (Fin n₀))
    (simple : ∀ i, (paths i).Nodup) (allowed : localOrderAdmissible half k paths)
    (caps : listOutputAverageCaps paths) (hn₀ : 0<n₀) (hp₀ : 0<p₀) (hC : 0<C)
    (nFit : n₀≤n) (pFit : p₀≤p) :
    let K : ℕ := ∑ i, (paths i).length
    0<K → K≤M → M*n₀≤C*K*n → M*p₀≤C*K*p →
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M≤2*C*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ listOutputAverageCaps clean ∧
      (Function.Injective paths → (∀ i, paths i≠[]) →
        Function.Injective clean ∧ ∀ i, clean i≠[]) := by
  let K : ℕ := ∑ i, (paths i).length
  change 0<K → K≤M → M*n₀≤C*K*n → M*p₀≤C*K*p → _
  intro hK mFit vertexMean rowMean
  let t := min (n/n₀) (min (p/p₀) (M/K))
  have ht : 0<t := lt_min (Nat.div_pos nFit hn₀) (lt_min (Nat.div_pos pFit hp₀) (Nat.div_pos mFit hK))
  have roundDown {limit block : ℕ} (positive : 0<block) (fits : block≤limit) : limit≤2*(limit/block*block) := by
    have some : 0<limit/block := Nat.div_pos fits positive
    calc
      limit ≤ block*(limit/block+1) := (Nat.lt_mul_div_succ limit positive).le
      _ ≤ block*(2*(limit/block)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have axis {budget size : ℕ} (positive : 0<size) (fits : size≤budget)
      (mean : M*size≤C*K*budget) : M≤2*C*K*(budget/size) := by
    apply Nat.le_of_mul_le_mul_right _ positive
    calc
      M*size ≤ C*K*budget := mean
      _ ≤ (C*K)*(2*(budget/size*size)) := Nat.mul_le_mul_left _ (roundDown positive fits)
      _ = (2*C*K*(budget/size))*size := by ring
  have massBound : M≤2*C*K*(M/K) := calc
    M ≤ 2*(M/K*K) := roundDown hK mFit
    _ = (2*1)*K*(M/K) := by ring
    _ ≤ (2*C)*K*(M/K) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hC))
  have enough : M≤2*C*K*t := by
    simp only [t,mul_min]
    exact le_min (axis hn₀ nFit vertexMean) (le_min (axis hp₀ pFit rowMean) massBound)
  have vertexFit : t*n₀≤n :=
    (Nat.mul_le_mul_right _ (min_le_left _ _)).trans (Nat.div_mul_le_self _ _)
  have rowFit : t*p₀≤p :=
    (Nat.mul_le_mul_right _ ((min_le_right _ _).trans (min_le_left _ _))).trans (Nat.div_mul_le_self _ _)
  have totalFit : t*K≤M :=
    (Nat.mul_le_mul_right _ ((min_le_right _ _).trans (min_le_right _ _))).trans (Nat.div_mul_le_self _ _)
  obtain ⟨clean,cleanSimple,cleanLegal,mass,cleanCaps,cleanDistinct⟩ :=
    exists_disjoint_list_copies_output_caps paths ht simple allowed caps
  change (∑ i, (clean i).length)=t*K at mass
  refine ⟨t*n₀,vertexFit,t*p₀,rowFit,clean,cleanSimple,cleanLegal,?_,mass.le.trans totalFit,cleanCaps,cleanDistinct⟩
  rw [mass]
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using enough


/-- A collection of blocks covering a constant fraction of the mass and
using no more than the original total support on either axis contains
one block with both compatible means. No comparability among the blocks
or binning of their means is required. -/
theorem exists_compatible_path_block_of_support_sums {J : Type*} [Fintype J]
    {n p M C : ℕ} (hn : 0<n) (hp : 0<p) (hM : 0<M)
    (vertices rows mass : J → ℕ)
    (vertexBudget : ∑ j, vertices j ≤ n) (rowBudget : ∑ j, rows j ≤ p)
    (cover : M ≤ C*∑ j, mass j) :
    ∃ j, 0<mass j ∧ M*vertices j≤(4*C)*mass j*n ∧ M*rows j≤(4*C)*mass j*p := by
  by_contra! none
  have poor (j : J) : ((4*C)*mass j)*(n*p)≤M*(vertices j*p+rows j*n) := by
    by_cases positive : 0<mass j
    · by_cases nearV : M*vertices j≤(4*C)*mass j*n
      · have farR := none j positive nearV
        calc
          ((4*C)*mass j)*(n*p) = ((4*C)*mass j*p)*n := by ring
          _ ≤ (M*rows j)*n := Nat.mul_le_mul_right _ farR.le
          _ ≤ M*(vertices j*p+rows j*n) := by
            apply (Nat.mul_assoc M _ _).le.trans
            exact Nat.mul_le_mul_left M (by omega)
      · have farV := Nat.lt_of_not_ge nearV
        calc
          ((4*C)*mass j)*(n*p) = ((4*C)*mass j*n)*p := by ring
          _ ≤ (M*vertices j)*p := Nat.mul_le_mul_right _ farV.le
          _ ≤ M*(vertices j*p+rows j*n) := by
            apply (Nat.mul_assoc M _ _).le.trans
            exact Nat.mul_le_mul_left M (by omega)
    · have zero : mass j=0 := by omega
      simp [zero]
  have left : 4*M*(n*p)≤((4*C)*(∑ j, mass j))*(n*p) := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (n*p) (Nat.mul_le_mul_left 4 cover)
  have bound : ((4*C)*(∑ j, mass j))*(n*p) ≤ 2*M*(n*p) := calc
    _ = ∑ j, ((4*C)*mass j)*(n*p) := by rw [Finset.mul_sum,Finset.sum_mul]
    _ ≤ ∑ j, M*(vertices j*p+rows j*n) := Finset.sum_le_sum (fun j _ => poor j)
    _ = M*((∑ j, vertices j)*p+(∑ j, rows j)*n) := by
      simp only [Nat.mul_add,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul]
    _ ≤ M*(n*p+p*n) := Nat.mul_le_mul_left _
      (Nat.add_le_add (Nat.mul_le_mul_right _ vertexBudget) (Nat.mul_le_mul_right _ rowBudget))
    _ = 2*M*(n*p) := by ring
  have impossible := Nat.le_of_mul_le_mul_right (left.trans bound) (Nat.mul_pos hn hp)
  omega


/-- A bounded-support covering by factor-four admissible blocks suffices
for the constant-fraction conclusion. The blocks may have very different
means, and the result can preserve distinct nonempty rows. -/
theorem exists_output_caps_of_path_block_cover {J : Type*} [Fintype J]
    {n p M C k : ℕ} {half : Bool} (hn : 0<n) (hp : 0<p) (hM : 0<M)
    (vertices rows : J → ℕ) (paths : ∀ j, Fin (rows j) → List (Fin (vertices j)))
    (support : ∀ j, 0<vertices j ∧ 0<rows j)
    (simple : ∀ j i, (paths j i).Nodup) (allowed : ∀ j, localOrderAdmissible half k (paths j))
    (caps : ∀ j, listOutputAverageCaps (paths j))
    (vertexBudget : ∑ j, vertices j ≤ n) (rowBudget : ∑ j, rows j ≤ p) :
    let mass := fun j => ∑ i, (paths j i).length
    M≤C*∑ j, mass j → (∑ j, mass j)≤M →
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M≤8*C*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ listOutputAverageCaps clean ∧
      ((∀ j, Function.Injective (paths j)) → (∀ j i, paths j i≠[]) →
        Function.Injective clean ∧ ∀ i, clean i≠[]) := by
  let mass := fun j => ∑ i, (paths j i).length
  change M≤C*∑ j, mass j → (∑ j, mass j)≤M → _
  intro covered total
  have bound {values : J → ℕ} (j : J) : values j≤∑ i, values i :=
    Finset.single_le_sum (f := values) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  obtain ⟨j,positive,vertexMean,rowMean⟩ :=
    exists_compatible_path_block_of_support_sums hn hp hM vertices rows mass vertexBudget rowBudget covered
  have cpos : 0<4*C := by
    apply Nat.mul_pos (by decide)
    by_contra! no
    simp [show C=0 by omega] at covered
    omega
  obtain ⟨v,vFit,q,qFit,clean,valid,legal,retained,mFit,cleanCaps,dt⟩ :=
    exists_output_caps_from_compatible_path_block (paths j) (simple j) (allowed j) (caps j)
      (support j).1 (support j).2 cpos ((bound j).trans vertexBudget) ((bound j).trans rowBudget)
      positive ((bound j).trans total) vertexMean rowMean
  exact ⟨v,vFit,q,qFit,clean,valid,legal,by simpa only [← Nat.mul_assoc] using retained,mFit,cleanCaps,
    fun distinct nonempty => dt (distinct j) (nonempty j)⟩

end OnlineReachabilityPreservers
