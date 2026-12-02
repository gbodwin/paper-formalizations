import Mathlib.Data.Fintype.Perm
import OnlineReachabilityPreservers.HalfSixTriangleCoverLimits
import OnlineReachabilityPreservers.HighGirthSupportTemplate
import OnlineReachabilityPreservers.ReducedWordIncidenceGirth

/-! A dense family lies outside all three incidence-cover budget tests. -/

namespace OnlineReachabilityPreservers.SourceAudit

open Finset
local notation "Before" => SourceAudit.BeforeIn

private theorem sum_template_labels {n t : ℕ} (f : Fin (n*t) → ℕ) :
    (∑ i, f i)=∑ g : Fin n, ∑ j : Fin t, f (finProdFinEquiv (g,j)) := by
  calc
    _ = ∑ r : Fin n × Fin t, f (finProdFinEquiv r) :=
      Fintype.sum_equiv finProdFinEquiv.symm _ _ (fun i => (congrArg f (finProdFinEquiv.apply_symm_apply i)).symm)
    _ = _ := Fintype.sum_prod_type _

private theorem supportTemplateRows_length_sum {n t : ℕ} {U V : Type*} (template : Fin t → List U)
    (embed : Fin n → U ↪ V) : (∑ i, (supportTemplateRows template embed i).length)=n*(∑ j, (template j).length) := by
  rw [sum_template_labels]
  simp [supportTemplateRows]

private theorem chainPruned_row_degree (v : Fin 39) :
    (∑ i : Fin 4, if v∈coverChainPrunedRows i then 1 else 0)≤1+(if v∈coverChainDouble then 1 else 0) := by
  have bound := coverChainRows_pruned_counts.2.2 v
  rw [coverChainRows_pruned_eq] at bound
  simpa only [occurrences,card_filter,List.mem_toFinset] using bound

private def coverChainForward (i : Fin 3) : List (Fin 39) :=
  (coverChainRows i.castSucc).drop ((coverChainRows i.castSucc).length-13)

private theorem coverChainForward_length : ∀ i : Fin 3, (coverChainForward i).length=13 := by decide

private theorem coverChainForward_occurrence : ∀ x : Fin 39,
    (∑ i : Fin 3, if x∈coverChainForward i then 1 else 0)=1 := by decide

/-- For each prescribed bridge cutoff there is a dense simple system
for which no erasure passes any of the three cover budget tests.
The pruned family admits the empty cover, and keeping the forward
blocks gives an original-average witness of half the original mass. -/
theorem exists_dense_fullFree_no_triangle_cover_budget (cutoff : ℕ) :
    ∃ n : ℕ, 0 < n ∧ ∃ paths : Fin (n*4) → List (Fin n),
      Function.Injective paths ∧ (∀ i, paths i≠[] ∧ (paths i).Nodup) ∧
      BridgeFree (Before paths) (max cutoff 6) ∧
      (∑ i, (paths i).length)=78*n ∧
      (∑ i, (removeOppositeIntersections paths i).length)=42*n ∧
      8*max n (n*4)<(∑ i, (paths i).length) ∧
      (∃ clean : Fin (n*3) → List (Fin n),
        Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧
        BridgeFree (Before clean) (max cutoff 6) ∧
        (∑ i, (clean i).length)=39*n ∧ frozenListCaps n (n*4) (78*n) clean) ∧
      FullThreeTriangleIncidenceCover (removeOppositeIntersections paths) ∅ ∧
      ∀ deleted : Finset (Fin (n*4) × Fin n),
        let M := ∑ i, (paths i).length
        let pruned := removeOppositeIntersections paths
        let K := ∑ i, (pruned i).length
        let C := (pieceIncidences pruned univ ∩ deleted).card
        let kept := erasePieceIncidences pruned deleted
        ¬(13*M+24*C≤24*K ∨
          ((2*(nonemptyTriangleRepairRows kept).card≤n*4 ∨ 2*(activeListVertices kept).card≤n) ∧ 5*M+12*C≤12*K)) := by
  classical
  let radius := 2*max cutoff 6
  have positive : 0 < radius := by have bound := le_max_right cutoff 6; omega
  let P := ReducedWordGroup 39 radius
  let _ : Fintype (ReducedWordBall 39 radius) := Fintype.ofFinite _
  let _ : Fintype P := inferInstanceAs (Fintype (Equiv.Perm (ReducedWordBall 39 radius)))
  let n := Fintype.card P
  have posN : 0 < n := Fintype.card_pos_iff.mpr ⟨1⟩
  let labels : P ≃ Fin n := Fintype.equivFin P
  let supports (g : Fin n) : List (Fin n) := (reducedWordSupport (labels.symm g)).map labels
  let embed (g : Fin n) : Fin 39 ↪ Fin n := (reducedWordSupportEmbedding positive (labels.symm g)).trans labels.toEmbedding
  have covered (g : Fin n) (x : Fin 39) : embed g x∈supports g :=
    List.mem_map.mpr ⟨_,reducedWordSupportEmbedding_mem positive (labels.symm g) x,rfl⟩
  have inSupport {g v : Fin n} : v∈supports g ↔ ∃ x : Fin 39, embed g x=v := by
    constructor
    · intro present
      obtain ⟨point,on,equal⟩ := List.mem_map.mp present
      obtain ⟨x,own⟩ := List.mem_ofFn.mp on
      exact ⟨x,(congrArg labels own).trans equal⟩
    · rintro ⟨x,rfl⟩
      exact covered g x
  let supportIso : (pathIncidenceGraph supports) ≃g
      (pathIncidenceGraph (reducedWordSupport (size := 39) (limit := radius))) :=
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
  have shortGirth : (4:ℕ∞)<(pathIncidenceGraph supports).egirth :=
    (show (4:ℕ∞)≤((2*max cutoff 6:ℕ):ℕ∞) by exact_mod_cast (show 4≤2*max cutoff 6 by have bound := le_max_right cutoff 6; omega)).trans_lt girth
  have flipped (a b : P) (present : a∈reducedWordSupport b) : b∈reducedWordSupport a := by
    obtain ⟨i,equal⟩ := List.mem_ofFn.mp present
    apply List.mem_ofFn.mpr
    refine ⟨i,?_⟩
    change reducedWordPermutation i*a=b
    rw [← equal,← mul_assoc,reducedWordPermutation_square,one_mul]
  have symmetric {a b : Fin n} (present : a∈supports b) : b∈supports a := by
    obtain ⟨point,on,image⟩ := List.mem_map.mp present
    have identity : point=labels.symm a := by simpa only [Equiv.symm_apply_apply] using congrArg labels.symm image
    exact List.mem_map.mpr ⟨labels.symm b,flipped _ _ (identity ▸ on),labels.apply_symm_apply b⟩
  have ownerCount (v : Fin n) : (occurrences (fun g => (supports g).toFinset) v).card=39 := by
    have owners : occurrences (fun g => (supports g).toFinset) v=(univ : Finset (Fin 39)).map (embed v) := by
      ext g
      simp only [mem_occurrences,List.mem_toFinset,mem_map,mem_univ,true_and,← inSupport]
      exact ⟨symmetric,symmetric⟩
    simp [owners]
  have mapInside (g : Fin n) (x : Fin 39) (row : List (Fin 39)) :
      embed g x∈row.map (embed g) ↔ x∈row := by
    constructor
    · intro member
      obtain ⟨u,present,image⟩ := List.mem_map.mp member
      exact (embed g).injective image ▸ present
    · exact fun present => List.mem_map.mpr ⟨x,present,rfl⟩
  have mapSupport {g : Fin n} {v : Fin n} {row : List (Fin 39)}
      (present : v∈row.map (embed g)) : v∈supports g := by
    obtain ⟨x,_,equal⟩ := List.mem_map.mp present
    exact equal ▸ covered g x
  let paths := supportTemplateRows coverChainRows embed
  have simple (i : Fin (n*4)) : (paths i).Nodup :=
    (coverChainRows_counts.2.1 _).2.map (embed _).injective
  have long (i : Fin (n*4)) : 2≤(paths i).length := by
    dsimp [paths,supportTemplateRows]
    rw [List.length_map]
    exact (by decide : ∀ j : Fin 4, 2≤(coverChainRows j).length) _
  have free : BridgeFree (Before paths) (max cutoff 6) :=
    supportTemplateRows_fullFree coverChainRows embed supports (fun j => (coverChainRows_counts.2.1 j).2)
      (coverChainRows_fullFree _) covered girth
  have Mval : (∑ i, (paths i).length)=78*n := by
    rw [supportTemplateRows_length_sum,coverChainRows_counts.2.2,Nat.mul_comm]
  let pruned := removeOppositeIntersections paths
  have prunedEq : pruned=supportTemplateRows coverChainPrunedRows embed := by
    rw [show pruned=removeOppositeIntersections (supportTemplateRows coverChainRows embed) from rfl,
      removeOppositeIntersections_supportTemplateRows coverChainRows embed supports
        (fun j => (coverChainRows_counts.2.1 j).2) covered shortGirth,coverChainRows_pruned_eq]
  have localPrunedMass : (∑ i, (coverChainPrunedRows i).length)=42 := by
    have value := coverChainRows_pruned_counts.1
    simpa only [coverChainRows_pruned_eq] using value
  have Kval : (∑ i, (pruned i).length)=42*n := by
    rw [prunedEq,supportTemplateRows_length_sum,localPrunedMass,Nat.mul_comm]
  have prunedLength (i : Fin (n*4)) : (pruned i).length≤14 := by
    rw [prunedEq]
    dsimp only [supportTemplateRows]
    rw [List.length_map]
    exact (by decide : ∀ j : Fin 4, (coverChainPrunedRows j).length≤14) _
  let extra (g : Fin n) := coverChainDouble.map (embed g)
  have extraTotal : (∑ v, (occurrences extra v).card)=3*n := by
    rw [sum_occurrences]
    simp [extra,show coverChainDouble.card=3 by decide,Nat.mul_comm]
  have localBound (g v : Fin n) :
      (∑ i : Fin 4, if v∈(coverChainPrunedRows i).map (embed g) then 1 else 0)≤
      (if v∈supports g then 1 else 0)+(if v∈extra g then 1 else 0) := by
    by_cases on : v∈supports g
    · obtain ⟨x,rfl⟩ := inSupport.mp on
      have double : embed g x∈extra g ↔ x∈coverChainDouble := by simp [extra]
      simpa only [mapInside,double,covered,ite_true] using chainPruned_row_degree x
    · have no (i : Fin 4) : v∉(coverChainPrunedRows i).map (embed g) := fun present => on (mapSupport present)
      simp [no]
  have degreeBound (v : Fin n) :
      (occurrences (fun i => (pruned i).toFinset) v).card≤39+(occurrences extra v).card := by
    rw [occurrences,card_filter,sum_template_labels]
    simp only [prunedEq,supportTemplateRows,Equiv.symm_apply_apply,List.mem_toFinset]
    apply (sum_le_sum fun g _ => localBound g v).trans
    rw [sum_add_distrib]
    have first : (∑ g : Fin n, if v∈supports g then 1 else 0)=39 := by
      simpa only [occurrences,card_filter,List.mem_toFinset] using ownerCount v
    rw [first]
    have extras : (∑ g : Fin n, if v∈extra g then 1 else 0)=(occurrences extra v).card := by
      rw [occurrences,card_filter]
    exact Nat.add_le_add_left extras.le _
  refine ⟨n,posN,paths,?_,fun i => ⟨List.ne_nil_of_length_pos (by have h := long i; omega),simple i⟩,
    free,Mval,Kval,?_,?_,?_,?_⟩
  · exact nontrivial_halfFree_paths_injective simple long (by have bound := le_max_right cutoff 6; omega) free.halfFree
  · rw [Mval,max_eq_right (by omega : n≤n*4)]
    omega
  · let clean := supportTemplateRows coverChainForward embed
    have contained (i : Fin 3) : (coverChainForward i).Sublist (coverChainRows i.castSucc) := List.drop_sublist _ _
    have forwardSimple (i : Fin 3) : (coverChainForward i).Nodup :=
      (contained i).nodup (coverChainRows_counts.2.1 i.castSucc).2
    have castInjective : Function.Injective (Fin.castSucc : Fin 3 → Fin 4) :=
      fun _ _ equal => Fin.ext (congrArg (fun x : Fin 4 => x.val) equal)
    have localFree : BridgeFree (Before coverChainForward) (max cutoff 6) := by
      intro d short
      exact ⟨fun b => ((coverChainRows_fullFree _) short).false
        (b.mapPaths Fin.castSucc castInjective (fun i _ _ step =>
          listBefore_of_sublist (paths := fun j : Fin 3 => coverChainRows j.castSucc)
            (coverChainRows_counts.2.1 i.castSucc).2 (contained i) step))⟩
    have cleanFree : BridgeFree (Before clean) (max cutoff 6) :=
      supportTemplateRows_fullFree coverChainForward embed supports forwardSimple localFree covered girth
    have cleanSimple (i : Fin (n*3)) : (clean i).Nodup := (forwardSimple _).map (embed _).injective
    have cleanLength (i : Fin (n*3)) : (clean i).length=13 := by
      dsimp only [clean,supportTemplateRows]
      rw [List.length_map,coverChainForward_length]
    have cleanMass : (∑ i, (clean i).length)=39*n := by
      rw [supportTemplateRows_length_sum,show (∑ i, (coverChainForward i).length)=39 from by decide,Nat.mul_comm]
    have cleanDegree (v : Fin n) : (occurrences (fun i => (clean i).toFinset) v).card=39 := by
      rw [occurrences,card_filter,sum_template_labels]
      simp only [clean,supportTemplateRows,Equiv.symm_apply_apply,List.mem_toFinset]
      have perSupport (g : Fin n) :
          (∑ i : Fin 3, if v∈(coverChainForward i).map (embed g) then 1 else 0)=(if v∈supports g then 1 else 0) := by
        by_cases on : v∈supports g
        · obtain ⟨x,rfl⟩ := inSupport.mp on
          simpa only [mapInside,covered,ite_true] using coverChainForward_occurrence x
        · have no (i : Fin 3) : v∉(coverChainForward i).map (embed g) := fun present => on (mapSupport present)
          simp [no,on]
      rw [show (∑ g : Fin n, ∑ i : Fin 3, if v∈(coverChainForward i).map (embed g) then 1 else 0)=
        ∑ g : Fin n, if v∈supports g then 1 else 0 from sum_congr rfl (fun g _ => perSupport g)]
      simpa only [occurrences,card_filter,List.mem_toFinset] using ownerCount v
    refine ⟨clean,?_,?_,cleanFree,cleanMass,?_⟩
    · exact nontrivial_halfFree_paths_injective cleanSimple (fun i => by rw [cleanLength]; decide)
        (by have bound := le_max_right cutoff 6; omega) cleanFree.halfFree
    · exact fun i => ⟨List.ne_nil_of_length_pos (by rw [cleanLength]; decide),cleanSimple i⟩
    · have realPositive : 0<(n:ℝ) := by exact_mod_cast posN
      unfold frozenListCaps
      constructor
      · intro v
        rw [cleanDegree]
        push_cast
        constructor
        · apply (div_le_iff₀ (by positivity)).mpr
          nlinarith only [realPositive]
        · apply (le_div_iff₀ realPositive).mpr
          nlinarith only [realPositive]
      · intro i
        rw [cleanLength]
        push_cast
        constructor
        · apply (div_le_iff₀ (by positivity)).mpr
          nlinarith only [realPositive]
        · apply (le_div_iff₀ (by positivity)).mpr
          nlinarith only [realPositive]
  · intro b _ _ _ _
    exact ((removeOppositeIntersections_fullFree simple free) (by have bound := le_max_right cutoff 6; omega : 1+2≤max cutoff 6)).false b
  · intro deleted
    let C := (pieceIncidences pruned univ ∩ deleted).card
    let kept := erasePieceIncidences pruned deleted
    let mass := ∑ i, (kept i).length
    let A := activeListVertices kept
    let B := nonemptyTriangleRepairRows kept
    have prunedSimple (i) := (removeOppositeIntersections_sublist paths i).nodup (simple i)
    have sub (i) : (kept i).Sublist (pruned i) := erasePieceIncidences_sublist pruned deleted i
    have keptSimple (i) := (sub i).nodup (prunedSimple i)
    have charged : mass+C=42*n := (erasePieceIncidences_mass_add_loss prunedSimple univ deleted).trans Kval
    have rowBound : mass≤14*B.card := calc
      _ = ∑ i : activeListIndices kept, (activeListPaths kept i).length := (activeListPaths_mass kept keptSimple).symm
      _ ≤ ∑ _ : activeListIndices kept, 14 := sum_le_sum fun i _ =>
        (activeListPaths_length kept keptSimple i).le.trans ((sub i.val).length_le.trans (prunedLength i.val))
      _ = 14*(activeListIndices kept).card := by
        rw [sum_const,card_univ,Fintype.card_coe]
        exact Nat.mul_comm _ _
      _ = 14*B.card := rfl
    have selectedDegree (v : Fin n) :
        (occurrences (fun i => (kept i).toFinset) v).card≤39+(occurrences extra v).card := by
      apply (card_le_card ?_).trans (degreeBound v)
      intro i present
      have own : v∈(kept i).toFinset := (mem_occurrences (marks := fun i => (kept i).toFinset)).mp present
      exact (mem_occurrences (marks := fun i => (pruned i).toFinset)).mpr
        (List.mem_toFinset.mpr ((sub i).subset (List.mem_toFinset.mp own)))
    have activeSimple := activeListPaths_simple kept keptSimple
    have vertexBound : mass≤39*A.card+3*n := calc
      _ = ∑ i, (activeListPaths kept i).length := (activeListPaths_mass kept keptSimple).symm
      _ = ∑ w : A, (occurrences (fun i => (activeListPaths kept i).toFinset) w).card :=
        (sum_congr rfl (fun i _ => (List.toFinset_card_of_nodup (activeSimple i)).symm)).trans (sum_occurrences _).symm
      _ ≤ ∑ w : A, (39+(occurrences extra w.val).card) := sum_le_sum fun w _ =>
        (activeListPaths_degree_le kept w).trans (selectedDegree w.val)
      _ ≤ _ := by
        rw [sum_add_distrib,A.sum_coe_sort (fun w => (occurrences extra w).card),sum_const,card_univ,Fintype.card_coe]
        change A.card*39+(∑ w ∈ A, (occurrences extra w).card)≤39*A.card+3*n
        rw [Nat.mul_comm A.card 39]
        exact Nat.add_le_add_left ((sum_le_sum_of_subset (subset_univ A)).trans_eq extraTotal) _
    change ¬(13*(∑ i, (paths i).length)+24*C≤24*(∑ i, (pruned i).length) ∨
      ((2*B.card≤n*4 ∨ 2*A.card≤n) ∧ 5*(∑ i, (paths i).length)+12*C≤12*(∑ i, (pruned i).length)))
    rw [Mval,Kval]
    rintro (paid | ⟨support,paid⟩)
    · omega
    · rcases support with fewRows | fewVertices <;> omega

end OnlineReachabilityPreservers.SourceAudit
