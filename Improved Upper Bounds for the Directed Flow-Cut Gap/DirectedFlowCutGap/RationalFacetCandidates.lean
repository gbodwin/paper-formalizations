import DirectedFlowCutGap.RationalFourierMotzkin
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Data.List.Sublists
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! A finite list of rational feasible points contains a minimizer for every
real linear objective on a nonempty bounded rational system. At an extreme
minimizer, a basis of tight constraint normals suffices to determine the point. -/
namespace DirectedFlowCutGap.RationalFacetCandidates

open RationalFourierMotzkin
open scoped BigOperators

private def negative {n : ℕ} (r : Row n) : Row n := ⟨fun i => -r.coeff i, -r.constant⟩

private theorem negative_eval {n : ℕ} (r : Row n) (x : Fin n → ℝ) :
    (negative r).eval x = -(r.eval x) := by
  simp only [negative, Row.eval, Rat.cast_neg, neg_mul, Finset.sum_neg_distrib, neg_add]

def solveTight {n : ℕ} (rows tight : List (Row n)) : Option (Fin n → ℚ) :=
  solve n (rows ++ tight.map negative)

theorem solveTight_none_of_base_none {n : ℕ} (rows tight : List (Row n))
    (absent : solveTight rows [] = none) : solveTight rows tight = none := by
  cases found : solveTight rows tight with
  | none => rfl
  | some q =>
    have feasible := solve_sound (rows ++ tight.map negative) q found
    have base := solve_complete rows q fun r present => feasible r (List.mem_append_left _ present)
    have unavailable : solve n rows = none := by
      simpa only [solveTight,List.map_nil,List.append_nil] using absent
    rw [unavailable] at base
    contradiction

def candidates {n : ℕ} (rows : List (Row n)) : List (Fin n → ℚ) :=
  rows.sublists.filterMap (solveTight rows)

def smallTightSubsets {n : ℕ} (rows : List (Row n)) : List (List (Row n)) :=
  (List.range (n+1)).flatMap fun size => rows.sublistsLen size

theorem mem_smallTightSubsets {n : ℕ} (rows tight : List (Row n)) :
    tight ∈ smallTightSubsets rows ↔ List.Sublist tight rows ∧ tight.length ≤ n := by
  constructor
  · intro listed
    obtain ⟨size,range,subset⟩ := List.mem_flatMap.mp listed
    obtain ⟨chosen,length⟩ := List.mem_sublistsLen.mp subset
    exact ⟨chosen,length.trans_le (Nat.le_of_lt_succ (List.mem_range.mp range))⟩
  · rintro ⟨chosen,length⟩
    exact List.mem_flatMap.mpr ⟨tight.length,List.mem_range.mpr (Nat.lt_succ_of_le length),
      List.mem_sublistsLen.mpr ⟨chosen,rfl⟩⟩

def boundedCandidates {n : ℕ} (rows : List (Row n)) : List (Fin n → ℚ) :=
  (smallTightSubsets rows).filterMap (solveTight rows)

theorem boundedCandidates_subset {n : ℕ} (rows : List (Row n)) :
    boundedCandidates rows ⊆ candidates rows := by
  intro q member
  obtain ⟨tight,listed,found⟩ := List.mem_filterMap.mp member
  exact List.mem_filterMap.mpr ⟨tight,List.mem_sublists.mpr ((mem_smallTightSubsets rows tight).mp listed).1,found⟩

theorem candidates_sound {n : ℕ} (rows : List (Row n)) (q : Fin n → ℚ)
    (member : q ∈ candidates rows) : Satisfies rows q := by
  obtain ⟨tight, _, result⟩ := List.mem_filterMap.mp member
  have all := solve_sound (rows ++ tight.map negative) q result
  exact fun r member => all r (List.mem_append_left _ member)

private def dot {n : ℕ} (c x : Fin n → ℝ) : ℝ := ∑ i, c i * x i

private theorem dot_shift {n : ℕ} (c x d : Fin n → ℝ) (s : ℝ) :
    dot c (x+s • d) = dot c x+s*dot c d := by
  simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem row_shift {n : ℕ} (r : Row n) (x d : Fin n → ℝ) (s : ℝ) :
    r.eval (x+s • d) = r.eval x+s*dot (fun i => (r.coeff i : ℝ)) d := by
  change (r.constant : ℝ) + dot (fun i => (r.coeff i : ℝ)) (x+s • d) = _
  rw [dot_shift, ← add_assoc]
  rfl

private theorem dot_sub {n : ℕ} (c x y : Fin n → ℝ) : dot c (x-y) = dot c x-dot c y := by
  simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem continuous_dot {n : ℕ} (c : Fin n → ℝ) : Continuous (dot c) := by
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)

private theorem continuous_row {n : ℕ} (r : Row n) : Continuous (fun x : Fin n → ℝ => r.eval x) :=
  continuous_const.add (continuous_dot _)

private def region {n : ℕ} (rows : List (Row n)) : Set (Fin n → ℝ) :=
  {x | Satisfies rows x}

private theorem region_closed {n : ℕ} (rows : List (Row n)) : IsClosed (region rows) := by
  induction rows with
  | nil => simp [region, Satisfies]
  | cons first rest ih =>
    have split : region (first::rest) = {x | 0 ≤ first.eval x} ∩ region rest := by
      ext x
      simp only [region, Set.mem_ofPred_eq, Set.mem_inter_iff, Satisfies, List.mem_cons]
      exact ⟨fun h => ⟨h first (.inl rfl), fun r member => h r (.inr member)⟩,
        fun h r member => member.elim (fun eq => eq ▸ h.1) (h.2 r)⟩
    rw [split]
    exact (isClosed_le continuous_const (continuous_row first)).inter ih

private theorem common_scale {A : Type*} (rows : List A) (slack slope : A → ℝ)
    (nonneg : ∀ r ∈ rows, 0 ≤ slack r)
    (fixed : ∀ r ∈ rows, slack r=0 → slope r=0) :
    ∃ s > 0, ∀ r ∈ rows, s*|slope r| ≤ slack r := by
  induction rows with
  | nil => exact ⟨1,zero_lt_one,by simp⟩
  | cons first rest ih =>
    obtain ⟨tail, tail_pos, tail_ok⟩ :=
      ih (fun r mem => nonneg r (.tail _ mem)) (fun r mem => fixed r (.tail _ mem))
    by_cases zero : slack first=0
    · refine ⟨tail,tail_pos,?_⟩
      intro r mem
      rcases List.mem_cons.mp mem with rfl | mem
      · rw [fixed _ (.head _) zero, zero, abs_zero, mul_zero]
      · exact tail_ok r mem
    · let head := slack first/(|slope first|+1)
      have pos : 0 < slack first := lt_of_le_of_ne (nonneg _ (.head _)) (Ne.symm zero)
      have denom : 0 < |slope first|+1 := by positivity
      have head_ok : head*|slope first| ≤ slack first := by
        have h : head*(|slope first|+1)=slack first := div_mul_cancel₀ _ (ne_of_gt denom)
        have nonneg_head : 0 ≤ head := (div_pos pos denom).le
        nlinarith
      refine ⟨min head tail, lt_min (div_pos pos denom) tail_pos, ?_⟩
      intro r mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)).trans head_ok
      · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)).trans (tail_ok r mem)

private theorem tight_unique {n : ℕ} (rows : List (Row n)) (c x y : Fin n → ℝ)
    (point : x ∈ ({z ∈ region rows | dot c z = dot c x}).extremePoints ℝ)
    (minimal : ∀ z ∈ region rows, dot c x ≤ dot c z)
    (fixed : ∀ r ∈ rows, r.eval x=0 → r.eval y=0) :
    y=x := by
  let d := y-x
  let slope (r : Row n) := dot (fun i => (r.coeff i : ℝ)) d
  obtain ⟨s, spos, small⟩ := common_scale rows (fun r => r.eval x) slope point.1.1 (by
    intro r mem zero
    have same := fixed r mem zero
    change dot (fun i => (r.coeff i : ℝ)) (y-x)=0
    rw [dot_sub]
    simp only [Row.eval] at same zero
    unfold dot
    linarith only [same,zero])
  let plus := x+s • d
  let minus := x+(-s) • d
  have plus_ok : plus ∈ region rows := by
    intro r mem
    change 0≤r.eval (x+s • d)
    rw [row_shift]
    have below := mul_le_mul_of_nonneg_left (neg_abs_le (slope r)) spos.le
    have bound := small r mem
    change 0 ≤ r.eval x+s*slope r
    linarith
  have minus_ok : minus ∈ region rows := by
    intro r mem
    change 0≤r.eval (x+(-s) • d)
    rw [row_shift]
    have above := mul_le_mul_of_nonneg_left (le_abs_self (slope r)) spos.le
    have bound := small r mem
    change 0 ≤ r.eval x+(-s)*slope r
    linarith
  have hp := minimal plus plus_ok
  have hm := minimal minus minus_ok
  change dot c x ≤ dot c (x+s • d) at hp
  change dot c x ≤ dot c (x+(-s) • d) at hm
  rw [dot_shift] at hp hm
  have plus_face : plus ∈ {z ∈ region rows | dot c z=dot c x} :=
    ⟨plus_ok, by change dot c (x+s • d)=dot c x; rw [dot_shift]; linarith⟩
  have minus_face : minus ∈ {z ∈ region rows | dot c z=dot c x} :=
    ⟨minus_ok, by change dot c (x+(-s) • d)=dot c x; rw [dot_shift]; linarith⟩
  have between : x ∈ openSegment ℝ plus minus := by
    have same : minus = x-s • d := by simp only [minus, sub_eq_add_neg, neg_smul]
    rw [same]
    let : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
    exact mem_openSegment_add_sub x (s • d)
  have same := point.2 plus_face minus_face between
  funext i
  have coordinate := congrFun same i
  change x i+s*(y i-x i)=x i at coordinate
  exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : s*(y i-x i)=0)).resolve_left spos.ne')

private theorem chooseRepresentatives {A B : Type*} [DecidableEq B] (key : A → B)
    (rows : List A) (wanted : Finset B) (covered : ∀ v ∈ wanted, ∃ r ∈ rows, key r = v) :
    ∃ chosen, List.Sublist chosen rows ∧ chosen.length = wanted.card ∧
      ∀ v ∈ wanted, ∃ r ∈ chosen, key r = v := by
  induction rows generalizing wanted with
  | nil =>
    have empty : wanted = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v member => by
      obtain ⟨r,found,_⟩ := covered v member
      simp at found
    subst wanted
    exact ⟨[],List.Sublist.refl _,rfl,by simp⟩
  | cons row rows ih =>
    by_cases takes : key row ∈ wanted
    · have remaining (v) (member : v ∈ wanted.erase (key row)) : ∃ r ∈ rows, key r = v := by
        obtain ⟨different,original⟩ := Finset.mem_erase.mp member
        obtain ⟨r,seen,equal⟩ := covered v original
        rcases List.mem_cons.mp seen with rfl | later
        · exact (different equal.symm).elim
        · exact ⟨r,later,equal⟩
      obtain ⟨chosen,subset,size,represents⟩ := ih (wanted.erase (key row)) remaining
      refine ⟨row::chosen,subset.cons_cons row,?_,?_⟩
      · rw [List.length_cons,size,Finset.card_erase_add_one takes]
      · intro v member
        by_cases same : key row = v
        · exact ⟨row,List.mem_cons_self ..,same⟩
        · obtain ⟨r,seen,equal⟩ := represents v (Finset.mem_erase.mpr ⟨Ne.symm same,member⟩)
          exact ⟨r,List.mem_cons_of_mem _ seen,equal⟩
    · have remaining (v) (member : v ∈ wanted) : ∃ r ∈ rows, key r = v := by
        obtain ⟨r,seen,equal⟩ := covered v member
        rcases List.mem_cons.mp seen with rfl | later
        · exact (takes (equal.symm ▸ member)).elim
        · exact ⟨r,later,equal⟩
      obtain ⟨chosen,subset,size,represents⟩ := ih wanted remaining
      exact ⟨chosen,subset.cons row,size,represents⟩

private def rowNormal {n : ℕ} (r : Row n) (i : Fin n) : ℝ := r.coeff i

private def rowNormals {n : ℕ} (rows : List (Row n)) : Set (Fin n → ℝ) :=
  {v | ∃ r ∈ rows, rowNormal r = v}

private theorem chooseSpanningRows {n : ℕ} (rows : List (Row n)) :
    ∃ chosen, List.Sublist chosen rows ∧ chosen.length ≤ n ∧
      Submodule.span ℝ (rowNormals chosen) = Submodule.span ℝ (rowNormals rows) := by
  classical
  let all := (rows.map rowNormal).toFinset
  have allEq : (all : Set (Fin n → ℝ)) = rowNormals rows := by
    ext v
    simp only [all,Finset.mem_coe,List.mem_toFinset,List.mem_map,rowNormals,Set.mem_ofPred_eq]
  obtain ⟨basis,included,spans,independent⟩ := exists_linearIndependent ℝ (all : Set (Fin n → ℝ))
  let finite := all.finite_toSet.subset included
  let wanted := finite.toFinset
  have wantedEq : (wanted : Set (Fin n → ℝ)) = basis := finite.coe_toFinset
  have wantedIndependent : LinearIndependent ℝ (fun v : ↥(wanted : Set (Fin n → ℝ)) => v.val) := by
    rw [wantedEq]
    exact independent
  have bound : wanted.card ≤ n := by
    simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using
      LinearIndependent.finset_card_le_finrank (b := wanted) wantedIndependent
  have covered (v) (member : v ∈ wanted) : ∃ r ∈ rows, rowNormal r = v := by
    have inside : v ∈ basis := wantedEq ▸ Finset.mem_coe.mpr member
    have original := included inside
    rwa [allEq] at original
  obtain ⟨chosen,subset,size,represented⟩ := chooseRepresentatives rowNormal rows wanted covered
  refine ⟨chosen,subset,size.trans_le bound,le_antisymm ?_ ?_⟩
  · apply Submodule.span_mono
    rintro v ⟨r,listed,rfl⟩
    exact ⟨r,subset.subset listed,rfl⟩
  · rw [← allEq,← spans]
    apply Submodule.span_mono
    intro v member
    exact represented v (Finset.mem_coe.mp (wantedEq.symm ▸ member))

private noncomputable def dotAt {n : ℕ} (x : Fin n → ℝ) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun v := dot v x
  map_add' a b := by simp only [dot,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' s a := by
    change dot (s • a) x = s*dot a x
    simp only [dot,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

private theorem rowNormal_eval_sub {n : ℕ} (r : Row n) (p q : Fin n → ℝ) :
    dot (rowNormal r) (q-p) = r.eval q-r.eval p := by
  rw [dot_sub]
  simp only [dot,rowNormal,Row.eval]
  ring

set_option maxHeartbeats 1700000 in
/-- At an extreme minimizer at most one row per dimension suffices to
preserve all tight equalities. -/
theorem boundedCandidates_minimize_with_tight {n : ℕ} (rows : List (Row n)) (c x : Fin n → ℝ) (U : ℝ)
    (boxed : ∀ z, Satisfies rows z → ∀ i, -U ≤ z i ∧ z i ≤ U)
    (valid : Satisfies rows x) :
    ∃ q ∈ boundedCandidates rows, (∑ i, c i * (q i : ℝ)) ≤ (∑ i, c i * x i) ∧
      ∃ selected : List (Row n), selected.Sublist rows ∧ selected.length ≤ n ∧
        (∀ r ∈ selected, r.eval (fun i => (q i : ℝ)) = 0) ∧
        ∀ y : Fin n → ℝ, (∀ r ∈ selected, r.eval y = 0) → y = fun i => (q i : ℝ) := by
  classical
  have compact : IsCompact (region rows) :=
    isCompact_Icc.of_isClosed_subset (region_closed rows) (fun z hz =>
      ⟨fun i => (boxed z hz i).1, fun i => (boxed z hz i).2⟩)
  obtain ⟨base,base_ok,minimal⟩ :=
    compact.exists_isMinOn ⟨x,valid⟩ (continuous_dot c).continuousOn
  let face := {z ∈ region rows | dot c z=dot c base}
  have face_compact : IsCompact face := compact.inter_right (isClosed_eq (continuous_dot c) continuous_const)
  obtain ⟨p,extreme⟩ := face_compact.extremePoints_nonempty ⟨base,base_ok,rfl⟩
  have at_face : p ∈ face := extreme.1
  have minimum : ∀ z ∈ region rows, dot c p ≤ dot c z := by
    intro z hz
    rw [at_face.2]
    exact minimal hz
  have current_extreme : p ∈ ({z ∈ region rows | dot c z=dot c p}).extremePoints ℝ := by
    rwa [at_face.2]
  let tight := rows.filter fun r => decide (r.eval p=0)
  obtain ⟨selected,selectedRows,small,spans⟩ := chooseSpanningRows tight
  let system := rows ++ selected.map negative
  have tightZero (r) (listed : r ∈ tight) : r.eval p=0 := of_decide_eq_true (List.mem_filter.mp listed).2
  have unique (y : Fin n → ℝ) (zeroSelected : ∀ r ∈ selected, r.eval y = 0) : y = p := by
    let shift := dotAt (y-p)
    have annihilates : Submodule.span ℝ (rowNormals selected) ≤ LinearMap.ker shift := by
      apply Submodule.span_le.mpr
      rintro _ ⟨r,member,rfl⟩
      apply LinearMap.mem_ker.mpr
      change dot (rowNormal r) (y-p)=0
      rw [rowNormal_eval_sub,zeroSelected r member,tightZero r (selectedRows.subset member),sub_self]
    have fixed : ∀ r ∈ rows, r.eval p=0 → r.eval y=0 := by
      intro r member zero
      have listed : r ∈ tight := List.mem_filter.mpr ⟨member,decide_eq_true zero⟩
      have within : rowNormal r ∈ Submodule.span ℝ (rowNormals tight) :=
        Submodule.subset_span ⟨r,listed,rfl⟩
      rw [← spans] at within
      have diff : dot (rowNormal r) (y-p)=0 := LinearMap.mem_ker.mp (annihilates within)
      rw [rowNormal_eval_sub,zero,sub_zero] at diff
      exact diff
    exact tight_unique rows c p y current_extreme minimum fixed
  have sat : Satisfies system p := by
    intro r member
    rcases List.mem_append.mp member with original | tight_member
    · exact at_face.1 r original
    · obtain ⟨t, remains, rfl⟩ := List.mem_map.mp tight_member
      have t_zero := tightZero t (selectedRows.subset remains)
      rw [negative_eval,t_zero,neg_zero]
  have exists_q := solve_complete system p sat
  cases produced : solve n system with
  | none => simp [produced] at exists_q
  | some q =>
    have cq := rational_to_real system q (solve_sound system q produced)
    let y : Fin n → ℝ := fun i => q i
    have zeroSelected (r) (member : r ∈ selected) : r.eval y=0 := by
      have original : r ∈ rows := (List.mem_filter.mp (selectedRows.subset member)).1
      have forward := cq r (List.mem_append_left _ original)
      have backward := cq (negative r) (List.mem_append_right _ (List.mem_map.mpr ⟨r,member,rfl⟩))
      rw [negative_eval] at backward
      exact le_antisymm (neg_nonneg.mp backward) forward
    have same := unique y zeroSelected
    have selectedIn : selected.Sublist rows := selectedRows.trans List.filter_sublist
    have chosen : selected ∈ smallTightSubsets rows :=
      (mem_smallTightSubsets rows selected).mpr ⟨selectedIn,small⟩
    refine ⟨q,List.mem_filterMap.mpr ⟨selected,chosen,produced⟩,?_,
      selected,selectedIn,small,zeroSelected,fun z hz => (unique z hz).trans same.symm⟩
    change dot c y ≤ dot c x
    rw [same]
    exact minimum x valid

theorem boundedCandidates_minimize {n : ℕ} (rows : List (Row n)) (c x : Fin n → ℝ) (U : ℝ)
    (boxed : ∀ z, Satisfies rows z → ∀ i, -U ≤ z i ∧ z i ≤ U)
    (valid : Satisfies rows x) :
    ∃ q ∈ boundedCandidates rows, (∑ i, c i * (q i : ℝ)) ≤ ∑ i, c i * x i := by
  obtain ⟨q, listed, lower, _⟩ := boundedCandidates_minimize_with_tight rows c x U boxed valid
  exact ⟨q, listed, lower⟩

theorem candidates_minimize {n : ℕ} (rows : List (Row n)) (c x : Fin n → ℝ) (U : ℝ)
    (boxed : ∀ z, Satisfies rows z → ∀ i, -U ≤ z i ∧ z i ≤ U)
    (valid : Satisfies rows x) :
    ∃ q ∈ candidates rows, (∑ i, c i * (q i : ℝ)) ≤ ∑ i, c i * x i := by
  obtain ⟨q,listed,bound⟩ := boundedCandidates_minimize rows c x U boxed valid
  exact ⟨q,boundedCandidates_subset rows listed,bound⟩

end DirectedFlowCutGap.RationalFacetCandidates
