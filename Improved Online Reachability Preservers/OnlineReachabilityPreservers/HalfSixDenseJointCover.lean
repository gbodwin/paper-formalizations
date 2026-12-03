import OnlineReachabilityPreservers.HalfSixDenseCoverLimits
import OnlineReachabilityPreservers.HighGirthJointIncidenceCover
import OnlineReachabilityPreservers.ReducedWordIncidenceGirth

/-! A dense family separates canonical pruning from joint incidence repair. -/

namespace OnlineReachabilityPreservers.SourceAudit

open Finset
local notation "Before" => SourceAudit.BeforeIn

private def jointDescending : List (Fin 49) := List.ofFn (Fin.rev : Fin 49 → Fin 49)

/-- One increasing row, followed by the four reversed blocks ending at zero. -/
def jointCoverTemplate (i : Fin 5) : List (Fin 49) :=
  if i=0 then List.finRange 49 else jointDescending.filter
    (fun v => decide (v=0 ∨ 12*(i.val-1)<v.val ∧ v.val≤12*i.val))

private theorem jointDescending_simple : jointDescending.Nodup :=
  List.nodup_ofFn_ofInjective (Fin.rev_injective (n := 49))

private theorem jointDescending_member (v : Fin 49) : v∈jointDescending := by
  unfold jointDescending
  exact List.mem_ofFn.mpr ⟨v.rev,Fin.rev_rev _⟩

private theorem jointDescending_comparison {i : Fin 5} {x y : Fin 49}
    (step : Before (fun _ : Fin 5 => jointDescending) i x y) : y.val<x.val := by
  have pos (v : Fin 49) : jointDescending.idxOf v=v.rev.val := by
    have bound : v.rev.val<jointDescending.length := by simpa [jointDescending] using v.rev.isLt
    have nth := jointDescending_simple.idxOf_getElem v.rev.val bound
    have value : jointDescending[v.rev.val]=v := by
      simp only [jointDescending,List.getElem_ofFn]
      exact Fin.rev_rev v
    rwa [value] at nth
  have h := step.2.2
  change jointDescending.idxOf x<jointDescending.idxOf y at h
  rw [pos, pos, Fin.val_rev, Fin.val_rev] at h
  omega

private theorem jointTemplate_simple (i : Fin 5) : (jointCoverTemplate i).Nodup := by
  by_cases zero : i=0
  · simpa only [jointCoverTemplate,ite_eq_left zero] using List.nodup_finRange 49
  · exact (show (jointCoverTemplate i).Sublist jointDescending by
      simp only [jointCoverTemplate,ite_eq_right zero]
      exact List.filter_sublist).nodup jointDescending_simple

private theorem jointTemplate_center_lt {x y : Fin 49} (step : Before jointCoverTemplate 0 x y) : x.val<y.val := by
  simpa [SourceAudit.BeforeIn,jointCoverTemplate] using step

private theorem jointTemplate_leaf_lt {i : Fin 5} {x y : Fin 49} (leaf : i≠0)
    (step : Before jointCoverTemplate i x y) : y.val<x.val := by
  have sub : (jointCoverTemplate i).Sublist jointDescending := by
    simpa only [jointCoverTemplate,ite_eq_right leaf] using
      (List.filter_sublist (l := jointDescending)
        (p := fun v => decide (v=0 ∨ 12*(i.val-1)<v.val ∧ v.val≤12*i.val)))
  exact jointDescending_comparison (listBefore_of_sublist jointDescending_simple sub step)

private theorem jointTemplate_leaf_member {i : Fin 5} {v : Fin 49} (leaf : i≠0)
    (on : v∈jointCoverTemplate i) : v=0 ∨ 12*(i.val-1)<v.val ∧ v.val≤12*i.val := by
  simpa only [jointCoverTemplate,ite_eq_right leaf,List.mem_filter,jointDescending_member,true_and,decide_eq_true_eq] using on

private theorem jointTemplate_leaf_common {i j : Fin 5} {v : Fin 49} (iLeaf : i≠0) (jLeaf : j≠0)
    (iOn : v∈jointCoverTemplate i) (jOn : v∈jointCoverTemplate j) (positive : 0<v.val) : i=j := by
  have notZero : v≠0 := by intro eq; simp [eq] at positive
  have hi := (jointTemplate_leaf_member iLeaf iOn).resolve_left notZero
  have hj := (jointTemplate_leaf_member jLeaf jOn).resolve_left notZero
  have iPos : 0 < i.val := Nat.pos_of_ne_zero (fun h => iLeaf (Fin.ext h))
  have jPos : 0 < j.val := Nat.pos_of_ne_zero (fun h => jLeaf (Fin.ext h))
  exact Fin.ext (by omega)

private theorem jointTemplate_leaf_steps_disjoint {i j : Fin 5} {x y z : Fin 49}
    (iLeaf : i≠0) (jLeaf : j≠0) (apart : i≠j)
    (first : Before jointCoverTemplate i x y) (second : Before jointCoverTemplate j y z) : False := by
  have less := jointTemplate_leaf_lt jLeaf second
  exact apart (jointTemplate_leaf_common iLeaf jLeaf first.2.1 second.1 (by omega))

private theorem jointTemplate_steps_unique {i j : Fin 5} {x y : Fin 49}
    (different : i≠j) (first : Before jointCoverTemplate i x y) (second : Before jointCoverTemplate j x y) : False := by
  by_cases iCenter : i=0
  · subst i
    exact (Nat.lt_asymm (jointTemplate_center_lt first) (jointTemplate_leaf_lt (Ne.symm different) second))
  by_cases jCenter : j=0
  · subst j
    exact (Nat.lt_asymm (jointTemplate_center_lt second) (jointTemplate_leaf_lt different first))
  have rising := jointTemplate_leaf_lt iCenter first
  exact different (jointTemplate_leaf_common iCenter jCenter first.1 second.1 (by omega))

private theorem jointTemplate_center_then_leaf {i j : Fin 5} {x y z : Fin 49}
    (iLeaf : i≠0) (jLeaf : j≠0) (river : Before jointCoverTemplate i x z)
    (first : Before jointCoverTemplate 0 x y) (second : Before jointCoverTemplate j y z)  : j < i → False := by
  intro ordered
  have above := jointTemplate_center_lt first
  have xPos : 0<x.val := by have h := jointTemplate_leaf_lt iLeaf river; omega
  have yPos : 0<y.val := by omega
  have xNonzero : x≠0 := by intro h; simp [h] at xPos
  have yNonzero : y≠0 := by intro h; simp [h] at yPos
  have xRange := (jointTemplate_leaf_member iLeaf river.1).resolve_left xNonzero
  have yRange := (jointTemplate_leaf_member jLeaf second.1).resolve_left yNonzero
  change j.val < i.val at ordered
  omega

/-- All half-bridges are excluded in the five-row local template. -/
theorem jointCoverTemplate_halfFree (cutoff : ℕ) : HalfBridgeFree (Before jointCoverTemplate) cutoff := by
  intro k _ b earlier
  cases k with
  | zero => exact jointTemplate_steps_unique (b.river_ne_arc _) b.riverStep (b.arcStep (0:Fin 1))
  | succ k =>
    have first := b.arcStep 0
    have second := b.arcStep 1
    by_cases centered : b.river=0
    · have firstLeaf : b.arc 0≠0 := fun eq => b.river_ne_arc 0 (centered.trans eq.symm)
      have secondLeaf : b.arc 1≠0 := fun eq => b.river_ne_arc 1 (centered.trans eq.symm)
      exact jointTemplate_leaf_steps_disjoint firstLeaf secondLeaf
        (fun eq => (by simp : (0:Fin (k+2))≠1) (b.distinctArcs eq)) first second
    have firstCenter : b.arc 0=0 := by
      by_contra firstLeaf
      have sourcePos : 0<(b.vertex 0).val := by have h := jointTemplate_leaf_lt centered b.riverStep; omega
      apply b.river_ne_arc 0
      exact jointTemplate_leaf_common centered firstLeaf b.riverStep.1 first.1 sourcePos
    have secondLeaf : b.arc 1≠0 := fun eq => (by simp : (0:Fin (k+2))≠1)
      (b.distinctArcs (firstCenter.trans eq.symm))
    cases k with
    | zero =>
      change b.arc 1<b.river at earlier
      exact jointTemplate_center_then_leaf centered secondLeaf b.riverStep (firstCenter ▸ first) second earlier
    | succ k =>
      have third := b.arcStep 2
      have zeroTwo : (0:Fin (k+3))≠2 := by
        intro eq
        have values := congrArg Fin.val eq
        change 0=2%(k+3) at values
        rw [Nat.mod_eq_of_lt (by omega : 2<k+3)] at values
        omega
      have oneTwo : (1:Fin (k+3))≠2 := by
        intro eq
        have values := congrArg Fin.val eq
        change 1%(k+3)=2%(k+3) at values
        rw [Nat.mod_eq_of_lt (by omega : 1<k+3),Nat.mod_eq_of_lt (by omega : 2<k+3)] at values
        omega
      have thirdLeaf : b.arc 2≠0 := fun eq => zeroTwo (b.distinctArcs (firstCenter.trans eq.symm))
      exact jointTemplate_leaf_steps_disjoint secondLeaf thirdLeaf
        (fun eq => oneTwo (b.distinctArcs eq)) second third

/-- The local template has no comparison triangle on three distinct rows. -/
theorem jointCoverTemplate_no_directed_triangle : IsEmpty (DirectedRowTriangle jointCoverTemplate) := by
  refine ⟨fun cycle => ?_⟩
  have ne01 : cycle.row 0≠cycle.row 1 := fun e => (by decide : (0:Fin 3)≠1) (cycle.distinctRows e)
  have ne12 : cycle.row 1≠cycle.row 2 := fun e => (by decide : (1:Fin 3)≠2) (cycle.distinctRows e)
  have ne20 : cycle.row 2≠cycle.row 0 := fun e => (by decide : (2:Fin 3)≠0) (cycle.distinctRows e)
  by_cases center0 : cycle.row 0=0
  · exact jointTemplate_leaf_steps_disjoint (fun eq => ne01 (center0.trans eq.symm))
      (fun eq => ne20 (eq.trans center0.symm)) ne12 (cycle.step 1) (cycle.step 2)
  by_cases center1 : cycle.row 1=0
  · exact jointTemplate_leaf_steps_disjoint (fun eq => ne12 (center1.trans eq.symm))
      center0 ne20 (cycle.step 2) (cycle.step 0)
  exact jointTemplate_leaf_steps_disjoint center0 center1 ne01 (cycle.step 0) (cycle.step 1)

private theorem jointTemplate_center_pruned : removeOppositeIntersections jointCoverTemplate 0=jointCoverTemplate 0 := by
  let _ : IsEmpty {j : Fin 5 // j<0} := ⟨fun j => not_lt_zero j.property⟩
  rw [removeOppositeIntersections]
  exact List.filter_eq_self.mpr (by simp)

private theorem jointTemplate_leaf_pruned_mem {i : Fin 5} (leaf : i≠0) (v : Fin 49) :
    v∈removeOppositeIntersections jointCoverTemplate i ↔ v=0 := by
  have zeroOn : (0:Fin 49)∈jointCoverTemplate i := by
    simp [jointCoverTemplate,leaf,jointDescending_member]
  rw [removeOppositeIntersections_mem]
  constructor
  · rintro ⟨present,kept⟩
    by_contra nonzero
    have earlier : (0:Fin 5) < i := Fin.pos_iff_ne_zero.mpr leaf
    rcases listBefore_total present zeroOn nonzero with first | second
    · apply kept
      refine ⟨0,earlier,0,first,?_⟩
      rw [show Before (removeOppositeIntersections jointCoverTemplate) 0 0 v ↔
        Before jointCoverTemplate 0 0 v by simp [SourceAudit.BeforeIn,jointTemplate_center_pruned]]
      have vPositive : 0<v.val := Nat.pos_of_ne_zero (fun eq => nonzero (Fin.ext eq))
      simpa [jointCoverTemplate,SourceAudit.BeforeIn] using vPositive
    · have impossible := jointTemplate_leaf_lt leaf second
      simp at impossible
  · rintro rfl
    refine ⟨zeroOn,?_⟩
    rintro ⟨j,earlier,u,first,second⟩
    have impossible := jointTemplate_leaf_lt leaf first
    simp at impossible

/-- Canonical opposite pruning retains the center and the four terminal zeros. -/
theorem jointCoverTemplate_pruned_mass : (∑ i, (removeOppositeIntersections jointCoverTemplate i).length)=53 := by
  have each (i : Fin 5) (leaf : i≠0) : (removeOppositeIntersections jointCoverTemplate i).length=1 := by
    have members : (removeOppositeIntersections jointCoverTemplate i).toFinset={(0:Fin 49)} := by
      ext v
      simp only [List.mem_toFinset,mem_singleton,jointTemplate_leaf_pruned_mem leaf]
    have simple := (removeOppositeIntersections_sublist jointCoverTemplate i).nodup (jointTemplate_simple i)
    rw [← List.toFinset_card_of_nodup simple,members,card_singleton]
  rw [Fin.sum_univ_succ,jointTemplate_center_pruned]
  have right : (∑ i : Fin 4, (removeOppositeIntersections jointCoverTemplate i.succ).length)=4 := by
    simp [each]
  rw [right]
  simp [jointCoverTemplate]

/-- Delete zero from the center, and all but one positive vertex from
 each leaf. -/
def jointCoverTemplateMask : Finset (Fin 5×Fin 49) :=
  insert (0,0) (univ.filter fun a => a.1≠0 ∧ a.2≠0 ∧ a.2.val≠12*a.1.val ∧ a.2∈jointCoverTemplate a.1)

theorem jointCoverTemplate_mask_covers : HalfSixJointIncidenceCover jointCoverTemplate jointCoverTemplateMask := by
  constructor
  · intro edge on
    obtain ⟨pair,paired,atPair⟩ := mem_biUnion.mp on
    obtain ⟨vertices,two,rfl⟩ := mem_image.mp atPair
    obtain ⟨subset,twoCount⟩ := mem_powersetCard.mp two
    obtain ⟨x,y,apart,rfl⟩ := card_eq_two.mp twoCount
    have ordered := (mem_filter.mp paired).2
    have xOn := mem_inter.mp (subset (mem_insert_self _ _))
    have yOn := mem_inter.mp (subset (mem_insert_of_mem (mem_singleton_self _)))
    have secondLeaf : pair.2≠0 := (lt_of_le_of_lt (Fin.zero_le _) ordered).ne'
    have center : pair.1=0 := by
      by_contra firstLeaf
      by_cases xZero : x=0
      · have yPos : 0<y.val := Nat.pos_of_ne_zero (fun eq => apart (xZero.trans (Fin.ext eq).symm))
        exact ordered.ne (jointTemplate_leaf_common firstLeaf secondLeaf
          (List.mem_toFinset.mp yOn.1) (List.mem_toFinset.mp yOn.2) yPos)
      · have xPos : 0<x.val := Nat.pos_of_ne_zero (fun eq => xZero (Fin.ext eq))
        exact ordered.ne (jointTemplate_leaf_common firstLeaf secondLeaf
          (List.mem_toFinset.mp xOn.1) (List.mem_toFinset.mp xOn.2) xPos)
    have hitZero (on : (0:Fin 49)∈({x,y}:Finset (Fin 49))) :
        ((({pair.1,pair.2}:Finset (Fin 5))×ˢ{ x,y })∩jointCoverTemplateMask).Nonempty := by
      refine ⟨(0,0),mem_inter.mpr ⟨mem_product.mpr ⟨?_,on⟩,mem_insert_self _ _⟩⟩
      rw [center]
      exact mem_insert_self _ _
    by_cases xZero : x=0
    · exact hitZero (xZero ▸ mem_insert_self x ({y}:Finset (Fin 49)))
    by_cases yZero : y=0
    · exact hitZero (yZero ▸ mem_insert_of_mem (mem_singleton_self y))
    have hitLeaf (v : Fin 49) (on : v∈({x,y}:Finset (Fin 49))) (inRow : v∈jointCoverTemplate pair.2)
        (positive : v≠0) (notChosen : v.val≠12*pair.2.val) :
        ((({pair.1,pair.2}:Finset (Fin 5))×ˢ{ x,y })∩jointCoverTemplateMask).Nonempty := by
      refine ⟨(pair.2,v),mem_inter.mpr ⟨mem_product.mpr ⟨mem_insert_of_mem (mem_singleton_self _),on⟩,?_⟩⟩
      exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,secondLeaf,positive,notChosen,inRow⟩)
    by_cases xChosen : x.val=12*pair.2.val
    · exact hitLeaf y (mem_insert_of_mem (mem_singleton_self _)) (List.mem_toFinset.mp yOn.2) yZero
        (fun eq => apart (Fin.ext (xChosen.trans eq.symm)))
    · exact hitLeaf x (mem_insert_self _ _) (List.mem_toFinset.mp xOn.2) xZero xChosen
  · constructor
    · intro v pattern _
      exact (jointCoverTemplate_no_directed_triangle.false (DirectedRowTriangle.ofTerminalPattern pattern)).elim
    · intro b cycle j _
      exact (jointCoverTemplate_no_directed_triangle.false cycle).elim

theorem jointCoverTemplate_exact_masses :
    (∑ i, (jointCoverTemplate i).length)=101 ∧
    (∑ i, (erasePieceIncidences jointCoverTemplate jointCoverTemplateMask i).length)=56 := by
  have original : (∑ i, (jointCoverTemplate i).length)=101 := by decide +kernel
  have cost : jointCoverTemplateMask.card=45 := by decide +kernel
  have supported : jointCoverTemplateMask⊆pieceIncidences jointCoverTemplate univ := by
    intro a on
    rcases mem_insert.mp on with rfl | other
    · exact mem_pieceIncidences.mpr ⟨mem_univ _,by simp [jointCoverTemplate]⟩
    · exact mem_pieceIncidences.mpr ⟨mem_univ _,(mem_filter.mp other).2.2.2.2⟩
  have balance := erasePieceIncidences_mass_add_loss jointTemplate_simple univ jointCoverTemplateMask
  rw [inter_eq_right.mpr supported,cost,original] at balance
  exact ⟨original,by omega⟩


private theorem jointCoverTemplate_exact_charges {n : ℕ} (large : 49≤n) :
    53*n≤quadraticWidthTrimCharge n (5*n) (101*n) (53*n)+frozenLowerPeelCharge n (5*n) (101*n) ∧
    quadraticWidthTrimCharge n (5*n) (101*n) (56*n)+frozenLowerPeelCharge n (5*n) (101*n)<56*n := by
  have positive : 0<n := by omega
  have rowPositive : 0<5*n := by omega
  have vertexWidth : 4*(101*n)/n=404 := by
    rw [show 4*(101*n)=404*n by ring,Nat.mul_div_cancel _ positive]
  have rowWidth : 4*(101*n)/(5*n)=80 := by
    rw [Nat.div_eq_iff (by omega : 0<5*n)]
    constructor <;> omega
  have vertexLower : (101*n-1)/(4*n)=25 := by
    rw [Nat.div_eq_iff (by omega : 0<4*n)]
    constructor <;> omega
  have rowLower : (101*n-1)/(4*(5*n))=5 := by
    rw [Nat.div_eq_iff (by omega : 0<4*(5*n))]
    constructor <;> omega
  have charge (k w : ℕ) : (k*n)^2/(w*n)=k^2*n/w := by
    rw [show (k*n)^2=(k^2*n)*n by ring,Nat.mul_div_mul_right _ _ positive]
  have lowerV : (3*n+1)/2≤2809*n/1616 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0<1616)]
    omega
  have lowerP : 3*n/2≤2809*n/1600 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0<1600)]
    omega
  have upperV : 3136*n/1616≤2*n := by
    rw [Nat.div_le_iff_le_mul (by decide : 0<1616)]
    omega
  have upperP : 3136*n/1600≤2*n := by
    rw [Nat.div_le_iff_le_mul (by decide : 0<1600)]
    omega
  simp only [frozenLowerPeelCharge,quadraticWidthTrimCharge,vertexWidth,rowWidth,vertexLower,rowLower,
    show 4*(404*n)=1616*n by ring,show 4*(80*(5*n))=1600*n by ring,charge]
  change 53*n≤2809*n/1616+2809*n/1600+(n*25+5*n*5) ∧
    3136*n/1616+3136*n/1600+(n*25+5*n*5)<56*n
  omega

/-- At every finite half-bridge cutoff a dense family separates the two
rounded width-and-peeling tests. Canonical pruning leaves mass 53 per
support and fails the test. A joint cover leaves 56 and passes it. -/
theorem exists_dense_halfFree_joint_cover_pays_width_charge (cutoff : ℕ) :
    ∃ n : ℕ, 49≤n ∧ ∃ paths : Fin (n*5) → List (Fin n),
      Function.Injective paths ∧ (∀ i, paths i≠[] ∧ (paths i).Nodup) ∧
      HalfBridgeFree (Before paths) (max cutoff 6) ∧
      IsEmpty (DirectedRowTriangle paths) ∧
      (∑ i, (paths i).length)=101*n ∧
      8*max n (n*5)<(∑ i, (paths i).length) ∧
      (∑ i, (removeOppositeIntersections paths i).length)=53*n ∧
      53*n≤quadraticWidthTrimCharge n (n*5) (101*n) (53*n)+frozenLowerPeelCharge n (n*5) (101*n) ∧
      ∃ deleted : Finset (Fin (n*5) × Fin n),
        HalfSixJointIncidenceCover paths deleted ∧
        (∑ i, (erasePieceIncidences paths deleted i).length)=56*n ∧
        quadraticWidthTrimCharge n (n*5) (101*n) (56*n)+frozenLowerPeelCharge n (n*5) (101*n)<56*n ∧
        ∃ v≤n, ∃ q≤n*5, ∃ clean : Fin q → List (Fin v),
          Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧
          HalfBridgeFree (Before clean) 6 ∧
          101*n≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤101*n ∧
          frozenListCaps n (n*5) (101*n) clean := by
  classical
  let radius := 2*max cutoff 6
  have positive : 0 < radius := by have bound := le_max_right cutoff 6; omega
  let P := ReducedWordGroup 49 radius
  let _ : Fintype (ReducedWordBall 49 radius) := Fintype.ofFinite _
  let _ : Fintype P := inferInstanceAs (Fintype (Equiv.Perm (ReducedWordBall 49 radius)))
  let n := Fintype.card P
  have posN : 0 < n := Fintype.card_pos_iff.mpr ⟨1⟩
  let labels : P ≃ Fin n := Fintype.equivFin P
  let supports (g : Fin n) : List (Fin n) := (reducedWordSupport (labels.symm g)).map labels
  let embed (g : Fin n) : Fin 49 ↪ Fin n := (reducedWordSupportEmbedding positive (labels.symm g)).trans labels.toEmbedding
  have covered (g : Fin n) (x : Fin 49) : embed g x∈supports g :=
    List.mem_map.mpr ⟨_,reducedWordSupportEmbedding_mem positive (labels.symm g) x,rfl⟩
  let supportIso : (pathIncidenceGraph supports) ≃g
      (pathIncidenceGraph (reducedWordSupport (size := 49) (limit := radius))) :=
    { toEquiv := Equiv.sumCongr labels.symm labels.symm
      map_rel_iff' := by
        intro a b
        cases a <;> cases b <;> simp [pathIncidenceGraph,supports,List.mem_map]
        all_goals
          constructor
          · intro on
            exact ⟨_,on,labels.apply_symm_apply _⟩
          · rintro ⟨point,on,image⟩
            exact (show point=_ by simpa only [Equiv.symm_apply_apply] using congrArg labels.symm image) ▸ on }
  have girth : ((2*max cutoff 6 : ℕ):ℕ∞)<(pathIncidenceGraph supports).egirth := by
    rw [supportIso.egirth_eq]
    exact reducedWordSupport_egirth _ _
  have enough : 49≤n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective (embed ⟨0,posN⟩) (embed ⟨0,posN⟩).injective
  have sixGirth : (6:ℕ∞)<(pathIncidenceGraph supports).egirth := by
    have bound : 6≤2*max cutoff 6 := by have := le_max_right cutoff 6; omega
    exact (show (6:ℕ∞)≤((2*max cutoff 6:ℕ):ℕ∞) by exact_mod_cast bound).trans_lt girth
  have fourGirth : (4:ℕ∞)<(pathIncidenceGraph supports).egirth :=
    (by norm_num : (4:ℕ∞)<6).trans sixGirth
  let paths := supportTemplateRows jointCoverTemplate embed
  let label : Fin (n*5) ≃ Fin n × Fin 5 := finProdFinEquiv.symm
  have simple (i : Fin (n*5)) : (paths i).Nodup := (jointTemplate_simple _).map (embed _).injective
  have long (i : Fin (n*5)) : 2≤(paths i).length := by
    change 2≤((jointCoverTemplate (label i).2).map (embed (label i).1)).length
    rw [List.length_map]
    exact (by decide +kernel : ∀ j, 2≤(jointCoverTemplate j).length) _
  have different : Function.Injective paths := by
    intro i j equal
    have onSupport {k v} (present : v∈paths k) : v∈supports (label k).1 := by
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp present
      exact covered _ _
    have sameOwner : (label i).1=(label j).1 := by
      by_contra separated
      have first : 0<(paths i).length := by have := long i; omega
      have second : 1<(paths i).length := by have := long i; omega
      let x := (paths i)[0]
      let y := (paths i)[1]
      have hx : x∈paths i := List.getElem_mem first
      have hy : y∈paths i := List.getElem_mem second
      have same := pathIncidenceGraph_unique_intersections_of_egirth fourGirth separated
        (onSupport hx) (onSupport (equal ▸ hx)) (onSupport hy) (onSupport (equal ▸ hy))
      exact (by decide : (0:ℕ)≠1) ((simple i).getElem_inj_iff.mp same)
    change (jointCoverTemplate (label i).2).map (embed (label i).1)=
      (jointCoverTemplate (label j).2).map (embed (label j).1) at equal
    rw [← sameOwner] at equal
    have sameSlot : (label i).2=(label j).2 := by
      have localDifferent : Function.Injective jointCoverTemplate := by decide +kernel
      exact localDifferent (List.map_injective_iff.mpr (embed (label i).1).injective equal)
    exact label.injective (Prod.ext sameOwner sameSlot)
  have free : HalfBridgeFree (Before paths) (max cutoff 6) :=
    supportTemplateRows_halfFree jointCoverTemplate embed supports jointTemplate_simple
      (jointCoverTemplate_halfFree _) covered girth
  have absent : IsEmpty (DirectedRowTriangle paths) :=
    supportTemplateRows_no_directed_triangle jointCoverTemplate embed supports jointTemplate_simple
      jointCoverTemplate_no_directed_triangle covered sixGirth
  have Mval : (∑ i, (paths i).length)=101*n := by
    rw [supportTemplateRows_length_sum,jointCoverTemplate_exact_masses.1,Nat.mul_comm]
  have Kval : (∑ i, (removeOppositeIntersections paths i).length)=53*n := by
    rw [removeOppositeIntersections_supportTemplateRows jointCoverTemplate embed supports jointTemplate_simple
      covered fourGirth,supportTemplateRows_length_sum,jointCoverTemplate_pruned_mass,Nat.mul_comm]
  let deleted := supportTemplateMask jointCoverTemplateMask embed
  have cover : HalfSixJointIncidenceCover paths deleted :=
    halfSixJointIncidenceCover_supportTemplateRows jointCoverTemplate jointCoverTemplateMask embed supports
      jointTemplate_simple jointCoverTemplate_mask_covers jointCoverTemplate_no_directed_triangle covered sixGirth
  have Jval : (∑ i, (erasePieceIncidences paths deleted i).length)=56*n := by
    rw [erasePieceIncidences_supportTemplateRows jointCoverTemplate jointCoverTemplateMask embed,
      supportTemplateRows_length_sum,jointCoverTemplate_exact_masses.2,Nat.mul_comm]
  have dense : 8*max n (n*5)<(∑ i, (paths i).length) := by
    rw [Mval,max_eq_right (by omega)]
    omega
  obtain ⟨oldCharge,newCharge⟩ := jointCoverTemplate_exact_charges enough
  rw [Nat.mul_comm 5 n] at oldCharge newCharge
  have valid (i : Fin (n*5)) : paths i≠[] ∧ (paths i).Nodup :=
    ⟨List.ne_nil_of_length_pos (by have := long i; omega),simple i⟩
  have erasedMass := erasePieceIncidences_mass_add_loss simple univ deleted
  have remaining : (∑ i, (paths i).length)-(pieceIncidences paths univ∩deleted).card=56*n := by
    rw [Jval,Mval] at erasedMass
    rw [Mval]
    omega
  have freeSix : HalfBridgeFree (Before paths) 6 := by
    intro d short bridge earlier
    exact free (short.trans (le_max_right _ _)) bridge earlier
  have witness := regularization_literal_frozen_half_six_of_joint_incidence_cover paths different valid
    freeSix posN (by omega)
    (by rw [Mval]; omega) deleted cover (by dsimp only; rw [remaining,Mval]; exact newCharge)
  rw [Mval] at witness
  exact ⟨n,enough,paths,different,valid,free,absent,Mval,dense,Kval,oldCharge,deleted,cover,Jval,newCharge,witness⟩

end OnlineReachabilityPreservers.SourceAudit
