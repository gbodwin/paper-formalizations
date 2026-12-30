import OnlineReachabilityPreservers.SplitClosedAppendix
import OnlineReachabilityPreservers.FrozenDistinctCleaning

/-! Separate witnesses at the starting averages in the proof of Lemma 23.
Reuse the four-thirds rectangle trimming calculation with split closure. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.SplitClosed
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {bound : ℕ → Prop} {half : Bool} {n p M : ℕ}

private theorem frozenListCaps_relabel {V I : Type}
    [LinearOrder V] [Fintype V] [LinearOrder I] [Fintype I] (paths : I → List V)
    (simple : ∀ i, (paths i).Nodup) {n p M : ℕ} {half : Bool}
    (allowed : Legal half bound paths)
    (caps : frozenListCaps n p M paths) :
    ∃ clean : Fin (Fintype.card I) → List (Fin (Fintype.card V)),
      (∀ i, (clean i).Nodup) ∧ Legal half bound clean ∧
      (∑ i, (clean i).length) = (∑ i, (paths i).length) ∧ frozenListCaps n p M clean := by
  let vIso : Fin (Fintype.card V) ≃o V := Fintype.orderIsoFinOfCardEq V rfl
  let iIso : Fin (Fintype.card I) ≃o I := Fintype.orderIsoFinOfCardEq I rfl
  have empty : localOrderAdmissible false 0 paths := by
    intro d h
    omega
  obtain ⟨cleanSimple, _, mass, degrees, lengths⟩ :=
    relabelListPathsFin_spec paths simple (half := false) (k := 0) empty
  refine ⟨relabelListPathsFin paths, cleanSimple, allowed.relabel simple, mass, ?_⟩
  exact ⟨fun v => by rw [degrees]; exact caps.1 (vIso v),
    fun i => by rw [lengths]; exact caps.2 (iIso i)⟩

variable {V I : Type} [LinearOrder V] [Fintype V] [LinearOrder I] [Fintype I]

omit [Fintype V] in
private theorem finish_frozen_rectangle {half : Bool} (pieces : I → List V)
    (pieceSimple : ∀ i, (pieces i).Nodup) (piecesFree : Legal half bound pieces)
    (A : Finset V) (B : Finset I) {M n p D L retention : ℕ} (aCap : A.card ≤ n) (bCap : B.card ≤ p)
    (retained : M ≤ retention*(∑ i : B, (rectanglePaths (fun j => (pieces j).toFinset) A B i).card))
    (total : (∑ i, (pieces i).toFinset.card) ≤ M)
    (minDegree : ∀ v : A, (M:ℝ)/(4*(n:ℝ)) ≤
      (occurrences (rectanglePaths (fun j => (pieces j).toFinset) A B) v).card)
    (minLength : ∀ i : B, (M:ℝ)/(4*(p:ℝ)) ≤
      (rectanglePaths (fun j => (pieces j).toFinset) A B i).card)
    (lengthCap : ∀ i : I, (pieces i).length ≤ L)
    (degreeCap : ∀ v : V, (occurrences (fun i => (pieces i).toFinset) v).card ≤ D)
    (capD : (D:ℝ) ≤ 4*(M:ℝ)/(n:ℝ)) (capL : (L:ℝ) ≤ 4*(M:ℝ)/(p:ℝ)) :
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ Legal half bound clean ∧
      M ≤ retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let Z (i : I) := (pieces i).toFinset
  let clean := restrictListPaths pieces A B
  let rectangle := rectanglePaths Z A B
  have same (i : B) : (clean i).toFinset = rectangle i := restrictListPaths_toFinset pieces A B i
  have cleanSimple (i : B) : (clean i).Nodup := restrictListPath_nodup (pieceSimple i.val) A
  have cleanLength (i : B) : (clean i).length = (rectangle i).card :=
    (List.toFinset_card_of_nodup (cleanSimple i)).symm.trans (congrArg Finset.card (same i))
  have equals : (fun i => (clean i).toFinset) = rectangle := funext same
  have mass : (∑ i : B, (clean i).length) = ∑ i : B, (rectangle i).card :=
    sum_congr rfl (fun i _ => cleanLength i)
  have caps : frozenListCaps n p M clean := by
    constructor
    · intro v
      rw [equals]
      exact ⟨minDegree v,
        (Nat.cast_le.mpr ((rectanglePaths_degree_le Z A B v).trans (degreeCap v.val))).trans capD⟩
    · intro i
      refine ⟨by rw [cleanLength]; exact minLength i, ?_⟩
      have cap : (clean i).length ≤ (pieces i.val).length := by
        rw [show (clean i).length = ((pieces i.val).toFinset ∩ A).card from
          restrictListPath_length (pieceSimple i.val) A]
        exact (card_le_card inter_subset_left).trans (List.toFinset_card_le _)
      exact (Nat.cast_le.mpr (cap.trans (lengthCap i.val))).trans capL
  have legal : Legal half bound clean := piecesFree.restrict pieceSimple A B
  obtain ⟨relabeled, relabeledSimple, relabeledLegal, relabeledMass, relabeledCaps⟩ :=
    frozenListCaps_relabel _ cleanSimple legal caps
  refine ⟨Fintype.card A, ?_, Fintype.card B, ?_, relabeled, relabeledSimple, relabeledLegal,
    ?_, ?_, relabeledCaps⟩
  · simpa only [Fintype.card_coe] using aCap
  · simpa only [Fintype.card_coe] using bCap
  · rw [relabeledMass, mass]
    exact retained
  · rw [relabeledMass, mass]
    exact (rectanglePaths_mass_le Z A B).trans total

private theorem frozen_cut_of_caps {half : Bool} (pieces : I → List V)
    (pieceSimple : ∀ i, (pieces i).Nodup) (piecesFree : Legal half bound pieces)
    {M n p D L vNum vDen pNum pDen retention : ℕ} (hn : 0 < n) (hp : 0 < p)
    (vPos : 0 < vDen) (pPos : 0 < pDen) (vRatio : vNum ≤ vDen) (pRatio : pNum ≤ pDen)
    (vertices : vNum*Fintype.card V ≤ vDen*n) (families : pNum*Fintype.card I ≤ pDen*p)
    (total : (∑ i, (pieces i).toFinset.card) ≤ M)
    (enough : (vDen*pDen)*(retention+2)*M ≤ 2*(vNum*pNum)*retention*(∑ i, (pieces i).toFinset.card))
    (lengthCap : ∀ i : I, (pieces i).length ≤ L)
    (degreeCap : ∀ v : V, (occurrences (fun i => (pieces i).toFinset) v).card ≤ D)
    (capD : (D:ℝ) ≤ 4*(M:ℝ)/(n:ℝ)) (capL : (L:ℝ) ≤ 4*(M:ℝ)/(p:ℝ)) :
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ Legal half bound clean ∧
      M ≤ retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨A,B,aCap,bCap,retained,minDegree,minLength⟩ :=
    balancedRectangle_subsystem_of_ratios_frozen (fun i => (pieces i).toFinset) hn hp
      vPos pPos vRatio pRatio vertices families enough
  exact finish_frozen_rectangle pieces pieceSimple piecesFree A B aCap bCap retained total minDegree minLength
    lengthCap degreeCap capD capL

/-- Restrict upper-capped pieces to the original budgets when both expanded
supports fit within four thirds of those budgets and enough mass survives. -/
theorem regularization_list_frozen_after_caps_with_room_of_mass {half : Bool} {n p M retention : ℕ}
    (paths : I → List V) (simple : ∀ i, (paths i).Nodup)
    (allowed : Legal half bound paths)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (vertices : 3*Fintype.card V ≤ 4*n) (families : 3*Fintype.card I ≤ 4*p)
    (lengthCap : ∀ i, (paths i).length ≤ 4*M/p)
    (degreeCap : ∀ v, (occurrences (fun i => (paths i).toFinset) v).card ≤ 4*M/n)
    (massCap : (∑ i, (paths i).length) ≤ M)
    (massFloor : 8*(retention+2)*M ≤ 9*retention*(∑ i, (paths i).length)) :
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ Legal half bound clean ∧
      M ≤ retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨_,_,capD⟩ := four_average_width hn dense
  obtain ⟨_,_,capL⟩ := four_average_width hp long
  have count : (∑ i, (paths i).toFinset.card) = ∑ i, (paths i).length :=
    sum_congr rfl fun i _ => List.toFinset_card_of_nodup (simple i)
  exact frozen_cut_of_caps paths simple allowed
    (M := M) (D := 4*M/n) (L := 4*M/p) (retention := retention)
    (vNum := 3) (vDen := 4) (pNum := 3) (pDen := 4)
    hn hp (by decide) (by decide) (by decide) (by decide) vertices families (count.trans_le massCap)
    (by
      rw [count]
      calc
        _ = 2*(8*(retention+2)*M) := by ring
        _ ≤ 2*(9*retention*(∑ i, (paths i).length)) := Nat.mul_le_mul_left 2 massFloor
        _ = _ := by ring)
    lengthCap degreeCap capD capL

theorem regularization_list_frozen_after_width_sublists_of_mass
    {half : Bool} {n p M retention : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    {kept : ListBlockIndex (splitListVertices rows (4*M/n)) (4*M/p) →
      List (ListVertexBlockIndex rows (4*M/n))}
    (sub : ∀ i, (kept i).Sublist (listRegularizedPaths rows (4*M/n) (4*M/p) i))
    (allowed : Legal half bound kept)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (upper : (∑ i, (rows i).length) ≤ M)
    (lower : 8*(retention+2)*M ≤ 9*retention*(∑ i, (kept i).length)) :
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ Legal half bound clean ∧
      M ≤ retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let K := ∑ i, (rows i).length
  let D := 4*M/n
  let L := 4*M/p
  let raw := listRegularizedPaths rows D L
  obtain ⟨widthD,trimD,_⟩ := four_average_width hn dense
  obtain ⟨widthL,trimL,_⟩ := four_average_width hp long
  change 0 < D at widthD
  change 0 < L at widthL
  obtain ⟨rawV,rawI⟩ := regularization_list_counts rows simple widthD widthL
  have vCap : 3*Fintype.card (ListVertexBlockIndex rows D) ≤ 4*n := by
    have less : K/D ≤ M/D := Nat.div_le_div_right upper
    simp only [Fintype.card_fin] at rawV
    change 3*(M/D) ≤ n at trimD
    change Fintype.card (ListVertexBlockIndex rows D) ≤ n+K/D at rawV
    omega
  have iCap : 3*Fintype.card (ListBlockIndex (splitListVertices rows D) L) ≤ 4*p := by
    have less : K/L ≤ M/L := Nat.div_le_div_right upper
    simp only [Fintype.card_fin] at rawI
    change 3*(M/L) ≤ p at trimL
    change Fintype.card (ListBlockIndex (splitListVertices rows D) L) ≤ p+K/L at rawI
    omega
  obtain ⟨mass,length,degree⟩ := regularization_list_mass_caps rows simple D L widthD widthL
  have keptSimple (i : ListBlockIndex (splitListVertices rows D) L) : (kept i).Nodup :=
    (sub i).nodup (listRegularizedPaths_simple rows simple D L i)
  have shorter (i : ListBlockIndex (splitListVertices rows D) L) : (kept i).length ≤ (raw i).length :=
    (sub i).length_le
  have cappedLength (i : ListBlockIndex (splitListVertices rows D) L) : (kept i).length ≤ L :=
    (shorter i).trans (length i)
  have cappedDegree (v : ListVertexBlockIndex rows D) :
      (occurrences (fun i => (kept i).toFinset) v).card ≤ D := by
    refine (card_le_card ?_).trans (degree v)
    intro i present
    have onKept : v ∈ kept i :=
      List.mem_toFinset.mp ((mem_occurrences (marks := fun j => (kept j).toFinset)).mp present)
    exact mem_occurrences.mpr (List.mem_toFinset.mpr ((sub i).subset onKept))
  exact regularization_list_frozen_after_caps_with_room_of_mass kept keptSimple allowed
    hn hp dense long vCap iCap cappedLength cappedDegree
    (((sum_le_sum fun i _ => shorter i).trans_eq mass).trans upper) lower

/-- Split with the original width caps when a retained subsystem has
sufficient mass, and the bridge condition survives those particular splits. -/
theorem regularization_list_frozen_after_width_blocks_of_mass {half : Bool} {n p M retention : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (allowed : Legal half bound (listRegularizedPaths paths (4*M/n) (4*M/p)))
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (upper : (∑ i, (paths i).length) ≤ M)
    (lower : 8*(retention+2)*M ≤ 9*retention*(∑ i, (paths i).length)) :
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ Legal half bound clean ∧
      M ≤ retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨widthD,_,_⟩ := four_average_width hn dense
  obtain ⟨widthL,_,_⟩ := four_average_width hp long
  have mass := (regularization_list_mass_caps paths simple _ _ widthD widthL).1
  exact regularization_list_frozen_after_width_sublists_of_mass paths simple
    (fun _ => List.Sublist.refl _) allowed hn hp dense long upper (by rw [mass]; exact lower)


/-- Every legal system above both linear terms has an indexed witness
with all four starting-average caps. -/
theorem frozen_input (hn : 0 < n) (hp : 0 < p)
    {rows : Fin p → List (Fin n)} (simple : ∀ i, (rows i).Nodup) (legal : Legal half bound rows)
    (dense : n ≤ mass rows) (long : p ≤ mass rows) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Family false half bound clean ∧
      mass rows ≤ 16 * mass clean ∧ mass clean ≤ mass rows ∧ frozenListCaps n p (mass rows) clean := by
  obtain ⟨v,hv,q,hq,clean,simpRows,free,kept,upper,caps⟩ :=
    regularization_list_frozen_after_width_blocks_of_mass (retention := 16) rows simple
      (legal.widths simple _ _) hn hp dense long le_rfl (by unfold mass; omega)
  have present (i) : clean i ≠ [] := by
    have pos : 0 < (mass rows:ℝ)/(4*(p:ℝ)) :=
      div_pos (Nat.cast_pos.mpr (hp.trans_le long)) (by positivity)
    exact List.length_pos_iff.mp (Nat.cast_pos.mp (pos.trans_le (caps.2 i).1))
  exact ⟨v,hv,q,hq,clean,⟨by simp,fun i => ⟨present i,simpRows i⟩,free⟩,kept,upper,caps⟩

theorem Maximum.dense {distinct : Bool} (top : Maximum distinct half bound n p M)
    (hp : 0 < p) : n ≤ M ∧ p ≤ M := by
  obtain ⟨rows,ok,rfl⟩ := top.1
  have long : p ≤ mass rows := calc
    _ = ∑ _ : Fin p, (1:ℕ) := by simp
    _ ≤ _ := sum_le_sum fun i _ => List.length_pos_of_ne_nil (ok.2.1 i).1
  refine ⟨?_,long⟩
  by_cases h : n ≤ p
  · exact h.trans long
  let z : Fin p := ⟨0,hp⟩
  let F (i : Fin p) : List (Fin n) := if i = z then List.finRange n else [⟨i.val,by omega⟩]
  have lz : (F z).length = n := by simp [F]
  have lt (i) (ne : i ≠ z) : (F i).length = 1 := by simp [F,ne]
  have inject : Function.Injective F := by
    intro i j eq
    have e := congrArg List.length eq
    by_cases a : i = z
    · by_cases b : j = z
      · exact a.trans b.symm
      · rw [a,lz,lt _ b] at e; omega
    · by_cases b : j = z
      · rw [b,lz,lt _ a] at e; omega
      · simp only [F,ite_eq_right a,ite_eq_right b,List.cons.injEq] at eq
        exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) eq.1)
  have legal : Legal half bound F := by
    have only {i x y} (step : Before F i x y) : i = z := by
      by_contra ne
      have e := And.intro step.1 step.2.1
      simp only [F,ite_eq_right ne,List.mem_singleton] at e
      exact listBefore_ne step (e.1.trans e.2.symm)
    intro k _
    apply Free.of_full
    intro W J _ S f d _
    exact ⟨fun b => f.last_ne b ((only (f.step (b.arcStep _))).trans (only (f.step b.riverStep)).symm)⟩
  have simple (i) : F i ≠ [] ∧ (F i).Nodup := by
    by_cases ne : i = z
    · subst i
      exact ⟨List.length_pos_iff.mp (by rw [lz]; omega),by simp [F,List.nodup_finRange]⟩
    · simp [F,ne]
  exact lz.symm.le.trans ((single_le_sum (f := fun i => (F i).length)
    (fun _ _ => Nat.zero_le _) (mem_univ z)).trans (top.2 F ⟨fun _ => inject,simple,legal⟩))

private theorem blocks {n p M width : ℕ} (widthPos : 0 < width)
    (pPos : 0 < p) (vertexFits : 2*width ≤ n) (pathFits : width*width ≤ p)
    (massLow : p ≤ M) (massHigh : M ≤ 8*p)
    (degreeLow : M ≤ 4*(n*width)) (degreeFits : n*width ≤ M) :
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ (∀ i, (clean i).length = 2) ∧ Legal half bound clean ∧
      M ≤ 8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let vertexBlocks := n/(2*width)
  let edgeBlocks := p/(width*width)
  let r := min vertexBlocks edgeBlocks
  let clean := frozenRectangleRows r width
  have nPos : 0 < n := (by positivity : 0 < 2*width).trans_le vertexFits
  have vFits : r*(2*width) ≤ n :=
    (Nat.mul_le_mul_right _ (min_le_left _ _)).trans (Nat.div_mul_le_self _ _)
  have pFits : r*(width*width) ≤ p :=
    (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (Nat.div_mul_le_self _ _)
  have mass : (∑ i, (clean i).length) = 2*(r*(width*width)) := by
    simp [clean,frozenRectangleRows,Nat.mul_comm]
  have retain : M ≤ 8*(2*(r*(width*width))) := by
    by_cases side : vertexBlocks ≤ edgeBlocks
    · have half : n ≤ 2*(r*(2*width)) := by
        rw [show r = vertexBlocks from min_eq_left side]
        exact floorBlockMass (by positivity) vertexFits
      calc
        _ ≤ 4*(n*width) := degreeLow
        _ ≤ 4*((2*(r*(2*width)))*width) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ half)
        _ = _ := by ring
    · have half : p ≤ 2*(r*(width*width)) := by
        rw [show r = edgeBlocks from min_eq_right (le_of_not_ge side)]
        exact floorBlockMass (by positivity) pathFits
      calc
        _ ≤ 8*p := massHigh
        _ ≤ _ := Nat.mul_le_mul_left _ half
  have upper : 2*(r*(width*width)) ≤ M := calc
    _ = (r*(2*width))*width := by ring
    _ ≤ n*width := Nat.mul_le_mul_right _ vFits
    _ ≤ _ := degreeFits
  refine ⟨_,vFits,_,pFits,clean,frozenRectangleRows_simple,(fun _ => by simp [clean,frozenRectangleRows]),rectangle r width,?_,?_,?_⟩
  · exact mass.symm ▸ retain
  · exact mass.symm ▸ upper
  · constructor
    · intro x
      rw [frozenRectangleRows_degree]
      constructor
      · apply (div_le_iff₀ (by positivity : 0 < (4:ℝ)*n)).mpr
        have cap : M ≤ width*(4*n) := by simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using degreeLow
        exact_mod_cast cap
      · apply (le_div_iff₀ (by positivity : 0 < (n:ℝ))).mpr
        exact_mod_cast (show width*n ≤ 4*M by rw [Nat.mul_comm]; omega)
    · intro i
      have len : (clean i).length = 2 := by simp [clean,frozenRectangleRows]
      rw [len]
      norm_num only [Nat.cast_ofNat]
      constructor
      · apply (div_le_iff₀ (by positivity : 0 < (4:ℝ)*p)).mpr
        exact_mod_cast (show M ≤ 2*(4*p) by omega)
      · apply (le_div_iff₀ (by positivity : 0 < (p:ℝ))).mpr
        exact_mod_cast (show 2*p ≤ 4*M by omega)

private def singletonExtendedRows {n q : ℕ} (paths : Fin q → List (Fin n)) :
    Fin (q+n) → List (Fin n) :=
  Fin.addCases paths (fun v => [v])

private theorem singletonExtendedRows_simple {n q : ℕ} {paths : Fin q → List (Fin n)}
    (simple : ∀ i, (paths i).Nodup) (i : Fin (q+n)) : (singletonExtendedRows paths i).Nodup := by
  refine Fin.addCases (motive := fun i => (singletonExtendedRows paths i).Nodup) ?_ ?_ i
  · intro j
    simpa [singletonExtendedRows] using simple j
  · intro v
    simp [singletonExtendedRows]

private theorem singletonExtendedRows_injective {n q : ℕ} {paths : Fin q → List (Fin n)}
    (injective : Function.Injective paths) (long : ∀ i, 2 ≤ (paths i).length) :
    Function.Injective (singletonExtendedRows paths) := by
  intro i
  refine Fin.addCases (motive := fun i => ∀ j, singletonExtendedRows paths i =
    singletonExtendedRows paths j → i = j) ?_ ?_ i
  · intro a j
    refine Fin.addCases (motive := fun j => singletonExtendedRows paths (Fin.castAdd n a) =
      singletonExtendedRows paths j → Fin.castAdd n a = j) ?_ ?_ j
    · intro b eq
      exact congrArg (Fin.castAdd n) (injective (by simpa [singletonExtendedRows] using eq))
    · intro v eq
      have lengths := congrArg List.length eq
      have bound := long a
      simp [singletonExtendedRows] at lengths
      omega
  · intro u j
    refine Fin.addCases (motive := fun j => singletonExtendedRows paths (Fin.natAdd q u) =
      singletonExtendedRows paths j → Fin.natAdd q u = j) ?_ ?_ j
    · intro a eq
      have lengths := congrArg List.length eq
      have bound := long a
      simp [singletonExtendedRows] at lengths
      omega
    · intro v eq
      have same : u = v := by simpa [singletonExtendedRows] using eq
      exact congrArg (Fin.natAdd q) same

private theorem extend {u q : ℕ} {paths : Fin q → List (Fin u)}
    (pos : 0 < q) (free : Legal half bound paths) :
    Legal half bound (singletonExtendedRows paths) := by
  have existing {i : Fin (q+u)} {x y : Fin u} (h : Before (singletonExtendedRows paths) i x y) :
      i.val < q := by
    refine Fin.addCases (motive := fun i => Before (singletonExtendedRows paths) i x y → i.val < q)
      (fun j _ => j.isLt) ?_ i h
    intro v step
    have points : x = v ∧ y = v := by
      simpa [singletonExtendedRows] using And.intro step.1 step.2.1
    exact (listBefore_ne step (points.1.trans points.2.symm)).elim
  have project {i : Fin (q+u)} {x y : Fin u}
      (step : Before (singletonExtendedRows paths) i x y) :
      Before paths (⟨i.val,existing step⟩ : Fin q) x y := by
    let previous : Fin q := ⟨i.val,existing step⟩
    have eq : Fin.castAdd u previous = i := Fin.ext rfl
    have row : singletonExtendedRows paths i = paths previous := by
      calc
        _ = singletonExtendedRows paths (Fin.castAdd u previous) := congrArg _ eq.symm
        _ = _ := by simp [singletonExtendedRows]
    unfold SourceAudit.BeforeIn at *
    exact row ▸ step

  let parent (i : Fin (q+u)) : Fin q := ⟨min i.val (q-1),by omega⟩
  have left {i : Fin (q+u)} (inside : i.val < q) : (parent i).val = i.val :=
    min_eq_left (by omega)
  have active {i x} (h : Used (Before (singletonExtendedRows paths)) i x) : i.val < q := by
    obtain ⟨_,h|h⟩ := h <;> exact existing h
  apply free.split
  refine ⟨parent,id,fun i j h => show min i.val (q-1) ≤ min j.val (q-1) from min_le_min_right _ h,?_,?_⟩
  · intro i x y step
    have e : parent i = ⟨i.val,existing step⟩ := Fin.ext (left (existing step))
    rw [e]
    exact project step
  · intro i j x y a b h e
    exact ⟨Fin.ext ((left (active a)).symm.trans
      ((congrArg Fin.val h).trans (left (active b)))),e⟩

private theorem singletonExtendedRows_degree {n q : ℕ} (paths : Fin q → List (Fin n)) (v : Fin n) :
    (occurrences (fun i => (singletonExtendedRows paths i).toFinset) v).card =
      (occurrences (fun i => (paths i).toFinset) v).card + 1 := by
  let original := occurrences (fun i => (paths i).toFinset) v
  let expand : Fin q ↪ Fin (q+n) := ⟨Fin.castAdd n,fun _ _ eq =>
    Fin.ext (congrArg (Fin.val : Fin (q+n) → ℕ) eq)⟩
  let extra := Fin.natAdd q v
  have different : extra ∉ original.map expand := by
    intro member
    obtain ⟨i,_,eq⟩ := mem_map.mp member
    have numeric : i.val = q+v.val := congrArg Fin.val eq
    omega
  have eq : occurrences (fun i => (singletonExtendedRows paths i).toFinset) v =
      insert extra (original.map expand) := by
    ext i
    refine Fin.addCases (motive := fun i => i ∈ occurrences (fun i => (singletonExtendedRows paths i).toFinset) v ↔
        i ∈ insert extra (original.map expand)) ?_ ?_ i
    · intro j
      have notAdded : Fin.castAdd n j ≠ extra := by
        intro same
        have numeric : j.val = q+v.val := congrArg Fin.val same
        omega
      rw [mem_insert,or_iff_right notAdded,mem_map]
      constructor
      · intro member
        refine ⟨j,?_,rfl⟩
        simpa [mem_occurrences,singletonExtendedRows,original] using member
      · rintro ⟨a,member,same⟩
        have eq : a = j := expand.injective same
        simpa [mem_occurrences,singletonExtendedRows,original,eq] using member
    · intro u
      have none : Fin.natAdd q u ∉ original.map expand := by
        intro member
        obtain ⟨j,_,same⟩ := mem_map.mp member
        have numeric : j.val = q+u.val := congrArg Fin.val same
        omega
      rw [mem_insert,or_iff_left none]
      simp [mem_occurrences,singletonExtendedRows,extra,eq_comm]
  rw [eq,card_insert_of_notMem different,card_map]

private theorem singletonExtendedRows_length {n q : ℕ} {paths : Fin q → List (Fin n)}
    (length : ∀ i, (paths i).length = 2) (i : Fin (q+n)) :
    1 ≤ (singletonExtendedRows paths i).length ∧ (singletonExtendedRows paths i).length ≤ 2 := by
  refine Fin.addCases (motive := fun i => 1 ≤ (singletonExtendedRows paths i).length ∧
    (singletonExtendedRows paths i).length ≤ 2) ?_ ?_ i
  · intro j
    simp [singletonExtendedRows,length j]
  · intro v
    simp [singletonExtendedRows]

private theorem frozen_cleaning_distinct_odd_block {h p M : ℕ} (hPos : 0 < h)
    (pathRoom : (2*h+1)*h < p) (long : p ≤ M) (massHigh : M ≤ 4*p)
    (degreeLow : M ≤ 4*((2*h+1)*(h+1))) (degreeFits : (2*h+1)*(h+1) ≤ M) :
    ∃ n' ≤ 2*h+1, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧
      (∀ i, (clean i).Nodup) ∧ Legal half bound clean ∧
      M ≤ 8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps (2*h+1) p M clean := by
  let paths := frozenRectangleRows 1 h
  let clean := singletonExtendedRows paths
  have hp : 0 < p := Nat.zero_lt_of_lt pathRoom
  have rowLength (i : Fin (1*(h*h))) : (paths i).length = 2 := by simp [paths,frozenRectangleRows]
  have lengths (i : Fin (1*(h*h)+1*(2*h))) : 1 ≤ (clean i).length ∧ (clean i).length ≤ 2 :=
    singletonExtendedRows_length rowLength i
  have nonempty (i : Fin (1*(h*h)+1*(2*h))) : clean i ≠ [] := by
    intro eq
    simpa [eq] using (lengths i).1
  have pCap : 1*(h*h)+1*(2*h) ≤ p := by
    have one : h ≤ h*h := by simpa using Nat.mul_le_mul_right h (Nat.succ_le_of_lt hPos)
    calc
      _ ≤ (2*h+1)*h := by simp only [Nat.one_mul]; nlinarith only [one]
      _ ≤ p := pathRoom.le
  have mass : (∑ i, (clean i).length) = (2*h)*(h+1) := by
    rw [Fin.sum_univ_add]
    simp [clean,singletonExtendedRows,rowLength]
    ring
  have degree (v : Fin (1*(2*h))) :
      (occurrences (fun i => (clean i).toFinset) v).card = h+1 := by
    rw [singletonExtendedRows_degree,frozenRectangleRows_degree]
  have free : Legal half bound paths := rectangle 1 h
  have simple := frozenRectangleRows_simple (r := 1) (w := h)
  have inj : Function.Injective paths := nontrivial_halfFree_paths_injective simple
    (fun i => (rowLength i).symm ▸ le_rfl) (k := 2) le_rfl (frozenRectangleRows_free 1 h 2).halfFree
  refine ⟨1*(2*h),by omega,_,pCap,clean,
    singletonExtendedRows_injective inj (fun i => (rowLength i).symm ▸ le_rfl),nonempty,
    singletonExtendedRows_simple simple,extend (by positivity) free,?_,?_,?_⟩
  · rw [mass]
    have size : 2*h+1 ≤ 2*(2*h) := by omega
    calc
      M ≤ 4*((2*h+1)*(h+1)) := degreeLow
      _ ≤ 4*((2*(2*h))*(h+1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ size)
      _ = _ := by ring
  · rw [mass]
    exact (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans degreeFits
  · constructor
    · intro v
      rw [degree]
      have nPos : (0:ℝ) < ((2*h+1 : ℕ):ℝ) := by positivity
      have low : M ≤ (h+1)*(4*(2*h+1)) := degreeLow.trans_eq (by ring)
      have high : (h+1)*(2*h+1) ≤ 4*M := by
        rw [Nat.mul_comm]
        omega
      exact ⟨(div_le_iff₀ (by positivity)).mpr (by exact_mod_cast low),
        (le_div_iff₀ nPos).mpr (by exact_mod_cast high)⟩
    · intro i
      have hpReal : (0:ℝ) < p := by exact_mod_cast hp
      have low : (M:ℝ)/(4*(p:ℝ)) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by
        have cap : (M:ℝ) ≤ 4*(p:ℝ) := by exact_mod_cast massHigh
        linarith)
      have high : (2:ℝ) ≤ 4*(M:ℝ)/(p:ℝ) := (le_div_iff₀ hpReal).mpr (by
        have cap : (p:ℝ) ≤ M := by exact_mod_cast long
        linarith)
      have atMost : ((clean i).length:ℝ) ≤ 2 := by exact_mod_cast (lengths i).2
      exact ⟨low.trans (by exact_mod_cast (lengths i).1),atMost.trans high⟩


private theorem small (bTwo : ∃ d, bound d ∧ 2 ≤ d) (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (nonempty : ∀ i, paths i ≠ []) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 2)
    (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ mass paths) (long : p ≤ mass paths)
    (small : mass paths ≤ 4*p) :
    let M := mass paths
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧
      (∀ i, (clean i).Nodup) ∧ Legal half bound clean ∧
      M ≤ 8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let M := mass paths
  by_cases sparse : M ≤ 4*n
  · let r := min n p
    let clean (i : Fin r) := [i]
    have legal : Legal half bound clean := by
      intro k _
      apply Free.of_full
      intro W J _ S f d _
      refine ⟨fun b => ?_⟩
      have e := f.step b.riverStep
      exact listBefore_ne e ((List.mem_singleton.mp e.1).trans (List.mem_singleton.mp e.2.1).symm)
    have size : (∑ i, (clean i).length) = r := by simp [clean]
    have caps {a : ℕ} (pos : 0 < a) (lo : a ≤ M) (hi : M ≤ 4*a) :
        (M:ℝ)/(4*(a:ℝ)) ≤ 1 ∧ (1:ℝ) ≤ 4*(M:ℝ)/a := by
      constructor
      · apply (div_le_iff₀ (by positivity)).mpr
        rw [one_mul]
        exact_mod_cast hi
      · apply (le_div_iff₀ (by positivity)).mpr
        rw [one_mul]
        exact_mod_cast (show a ≤ 4*M by omega)
    refine ⟨r,min_le_left _ _,r,min_le_right _ _,clean,?_,by simp [clean],by simp [clean],legal,
      ?_,?_,?_⟩
    · intro i j eq
      simpa [clean] using eq
    · rw [size]
      unfold r M at *
      omega
    · rw [size]
      exact (min_le_left _ _).trans dense
    · constructor
      · intro v
        have degree : occurrences (fun i => (clean i).toFinset) v = {v} := by
          ext i
          simp [mem_occurrences,clean,eq_comm]
        rw [degree,card_singleton,Nat.cast_one]
        exact caps hn dense sparse
      · intro i
        rw [show (clean i).length = 1 from rfl,Nat.cast_one]
        exact caps hp long small
  have two : 2 ≤ (2:ℕ) := le_rfl
  change M ≤ 4*p at small
  let w := (M+4*n-1)/(4*n)
  let h := w-1
  obtain ⟨wPos,cover,rounded⟩ := quarterMean_ceiling hn (hn.trans_le dense)
  change 0 < w at wPos
  change M ≤ 4*n*w at cover
  change 4*n*w ≤ M+4*n-1 at rounded
  have widthAtLeastTwo : 2 ≤ w := by
    by_contra smallWidth
    have widthOne : w = 1 := by omega
    rw [widthOne,Nat.mul_one] at cover
    exact sparse cover
  have wEq : w = h+1 := by dsimp [h]; omega
  have hPos : 0 < h := by omega
  have candidate : 4*n*h < M := by
    rw [wEq,Nat.mul_succ] at rounded
    omega
  have charge : n*h < p := by
    rw [Nat.mul_assoc] at candidate
    omega
  have degreeLow : M ≤ 4*(n*w) := by rwa [← Nat.mul_assoc]
  have degreeFits : n*w ≤ M := by
    rw [Nat.mul_assoc] at rounded
    change n ≤ M at dense
    omega
  have rowCount := distinctPathCount_le_square paths distinct nonempty simple two free
  have comparison : M ≤ n*(n-1)+p := listMass_le_ordered_pairs_add_paths paths simple free two
  have massCap : M ≤ 2*(n*n) := by
    have pairs := Nat.mul_le_mul_left n (show n-1 ≤ n by omega)
    rw [pow_two] at rowCount
    omega
  have eitherWidth : 2*w ≤ n+1 := by
    by_contra impossible
    have larger : n ≤ 2*h := by omega
    have multiply := Nat.mul_le_mul_left (2*n) larger
    have impossibleMass : 2*(n*n) ≤ 4*n*h := by
      calc
        _ = (2*n)*n := by ring
        _ ≤ (2*n)*(2*h) := multiply
        _ = _ := by ring
    omega
  by_cases fits : 2*w ≤ n
  · have square : w*w ≤ p := by
      calc
        w*w ≤ w*(2*h) := Nat.mul_le_mul_left _ (by omega)
        _ = (2*w)*h := by ring
        _ ≤ n*h := Nat.mul_le_mul_right _ fits
        _ ≤ p := charge.le
    obtain ⟨v,vCap,q,qCap,clean,cleanSimple,rowLen,cleanFree,mass,upper,caps⟩ :=
      blocks (half := half) (bound := bound) wPos hp fits square long
        (show M ≤ 8*p by change M ≤ 4*p at small; omega) degreeLow degreeFits
    have cleanDistinct : Function.Injective clean := by
      have twoOrMore (i : Fin q) : 2 ≤ (clean i).length := by rw [rowLen i]
      exact nontrivial_halfFree_paths_injective cleanSimple twoOrMore le_rfl (cleanFree.half_two bTwo)
    exact ⟨v,vCap,q,qCap,clean,cleanDistinct,(fun i empty => by simpa [empty] using rowLen i),
      cleanSimple,cleanFree,mass,upper,caps⟩
  have odd : n = 2*h+1 := by omega
  have oddCharge : (2*h+1)*h < p := by rwa [← odd]
  have oddLow : M ≤ 4*((2*h+1)*(h+1)) := by simpa only [← odd,← wEq] using degreeLow
  have oddFits : (2*h+1)*(h+1) ≤ M := by simpa only [← odd,← wEq] using degreeFits
  simpa only [← odd] using frozen_cleaning_distinct_odd_block (half := half) (bound := bound) hPos oddCharge
    long small oddLow oddFits

def Frozen (distinct half : Bool) (bound : ℕ → Prop) (n p M : ℕ) : Prop :=
  ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
    Family distinct half bound clean ∧ M ≤ 16 * mass clean ∧ mass clean ≤ M ∧
    frozenListCaps n p M clean

private theorem frozen_two (hn : 0 < n) (hp : 0 < p)
    (top : Maximum true half bound n p M) (two : ∃ k, bound k ∧ 2 ≤ k) :
    Frozen true half bound n p M := by
  obtain ⟨dense,long⟩ := top.dense hp
  obtain ⟨paths,ok,rfl⟩ := top.1
  have simple := fun i => (ok.2.1 i).2
  by_cases short : mass paths ≤ 4*p
  · obtain ⟨v,hv,q,hq,clean,inj,ne,nd,legal,kept,upper,caps⟩ :=
      small (half := half) two paths (ok.1 rfl) (fun i => (ok.2.1 i).1) simple
        (ok.2.2.half_two two) hn hp dense long short
    exact ⟨v,hv,q,hq,clean,⟨fun _ => inj,fun i => ⟨ne i,nd i⟩,legal⟩,
      kept.trans (Nat.mul_le_mul_right _ (by decide)),upper,caps⟩
  obtain ⟨v,hv,q,hq,clean,h,kept,upper,caps⟩ := frozen_input hn hp simple ok.2.2 dense long
  have inj := frozen_length_distinct_of_large_mean (fun i => (h.2.1 i).2) (h.2.2.half_two two)
    le_rfl hp (lt_of_not_ge short) caps
  exact ⟨v,hv,q,hq,clean,⟨fun _ => inj.1,h.2⟩,kept,upper,caps⟩

private theorem frozen_vacuous (hn : 0 < n) (hp : 0 < p)
    (top : Maximum true half bound n p M) (low : ¬ ∃ k, bound k ∧ 2 ≤ k) :
    Frozen true half bound n p M := by
  classical
  obtain ⟨rows,ok,e⟩ := top.1
  have trivial {q} (L : Fin q → List (Fin n)) : Legal half bound L := by
    intro k hk
    apply Free.of_full
    intro W J _ S f m hm
    exact (low ⟨k,hk,by omega⟩).elim
  have cap : M ≤ p*n := by
    have len (i) : (rows i).length ≤ n := by
      rw [← List.toFinset_card_of_nodup (ok.2.1 i).2]
      simpa using card_le_univ (rows i).toFinset
    rw [← e]
    exact (sum_le_sum fun i _ => len i).trans_eq (by simp)
  let q := min p n.factorial
  have count := simple_count univ (univ.image rows) (by
    intro l hl
    obtain ⟨i,_,rfl⟩ := mem_image.mp hl
    exact ⟨(ok.2.1 i).2,fun _ _ => mem_univ _⟩)
  rw [card_image_of_injective _ (ok.1 rfl),card_univ,card_univ,Fintype.card_fin,Fintype.card_fin] at count
  have budget : q ≤ p := min_le_left _ _
  have triple : p ≤ 3*q := by unfold q; omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin q) (β := Equiv.Perm (Fin n))
    (by rw [Fintype.card_perm,Fintype.card_fin,Fintype.card_fin]; exact min_le_right _ _)
  let L (i : Fin q) := List.ofFn (f i)
  have length (i) : (L i).length = n := List.length_ofFn
  have simple (i) : L i ≠ [] ∧ (L i).Nodup :=
    ⟨List.length_pos_iff.mp (by rw [length]; exact hn),List.nodup_ofFn.mpr (f i).injective⟩
  have inj : Function.Injective L :=
    fun _ _ eq => f.injective (Equiv.ext fun x => congrFun (List.ofFn_injective eq) x)
  let A := univ.image L
  let T := A ∪ univ.image rows
  have size : A.card = q := by rw [show A = univ.image L from rfl,card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  have room : p ≤ T.card := by
    have z := card_le_card (show univ.image rows ⊆ T from subset_union_right)
    rwa [card_image_of_injective _ (ok.1 rfl),card_univ,Fintype.card_fin] at z
  obtain ⟨U,sub,inside,num⟩ := exists_subsuperset_card_eq (show A ⊆ T from subset_union_left)
    (size.le.trans budget) room
  let g := (equivFinOfCardEq num).symm
  let C (i : Fin p) := (g i).val
  have fam : Family true half bound C := by
    refine ⟨fun _ => Subtype.val_injective.comp g.injective,?_,trivial C⟩
    intro i
    unfold C
    rcases mem_union.mp (inside (g i).property) with a|a
    · obtain ⟨j,_,eq⟩ := mem_image.mp a
      exact eq ▸ simple j
    · obtain ⟨j,_,eq⟩ := mem_image.mp a
      exact eq ▸ ok.2.1 j
  have upper : q*n ≤ M := calc
    _ = ∑ i, (L i).length := by simp [length]
    _ = ∑ l ∈ A, l.length := (sum_image (f := List.length) inj.injOn).symm
    _ ≤ ∑ l ∈ U, l.length := sum_le_sum_of_subset sub
    _ = ∑ l : U, l.val.length := (sum_attach U List.length).symm
    _ = mass C := (g.sum_comp fun l => l.val.length).symm
    _ ≤ M := top.2 C fam
  have scale := (Nat.mul_le_mul_right n triple)
  rw [Nat.mul_assoc] at scale
  have total : mass L = q*n := by simp [mass,length]
  have degree (v : Fin n) : (occurrences (fun i => (L i).toFinset) v).card = q := by
    have all : occurrences (fun i => (L i).toFinset) v = univ := by
      ext i
      exact iff_of_true (mem_occurrences.mpr (List.mem_toFinset.mpr
        (List.mem_ofFn.mpr ((f i).surjective v)))) (mem_univ _)
    rw [all,card_univ,Fintype.card_fin]
  refine ⟨n,le_rfl,q,budget,L,⟨fun _ => inj,simple,trivial L⟩,by rw [total]; omega,
    by rwa [total],?_,?_⟩
  · intro v
    rw [degree]
    constructor
    · apply (div_le_iff₀ (by positivity)).mpr
      exact_mod_cast (show M ≤ q*(4*n) by rw [mul_left_comm]; omega)
    · apply (le_div_iff₀ (by positivity)).mpr
      exact_mod_cast (show q*n ≤ 4*M by omega)
  · intro i
    rw [length]
    constructor
    · apply (div_le_iff₀ (by positivity)).mpr
      exact_mod_cast (show M ≤ n*(4*p) by rw [mul_left_comm,mul_comm n p]; omega)
    · apply (le_div_iff₀ (by positivity)).mpr
      exact_mod_cast (show n*p ≤ 4*M by rw [mul_comm]; omega)

/-- The proof's fixed starting averages admit a second witness for the
very same maximum. Both budget bounds and all four caps hold. -/
theorem Maximum.frozen {distinct : Bool} (top : Maximum distinct half bound n p M)
    (hn : 0 < n) (hp : 0 < p) : Frozen distinct half bound n p M := by
  cases distinct
  · obtain ⟨dense,long⟩ := top.dense hp
    obtain ⟨paths,ok,rfl⟩ := top.1
    exact frozen_input hn hp (fun i => (ok.2.1 i).2) ok.2.2 dense long
  · by_cases two : ∃ k, bound k ∧ 2 ≤ k
    · exact frozen_two hn hp top two
    · exact frozen_vacuous hn hp top two

theorem both {distinct : Bool} (hn : 0 < n) (hp : 0 < p)
    (feasible : ∃ rows : Fin p → List (Fin n), Family distinct half bound rows) :
    ∃ M, Maximum distinct half bound n p M ∧
      Clean distinct half bound n p M ∧ Frozen distinct half bound n p M := by
  obtain ⟨M,top,clean⟩ := general hn hp feasible
  exact ⟨M,top,clean,top.frozen hn hp⟩

end OnlineReachabilityPreservers.SplitClosed
