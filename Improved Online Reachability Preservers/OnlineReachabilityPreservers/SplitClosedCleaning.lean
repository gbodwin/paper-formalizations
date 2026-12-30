import OnlineReachabilityPreservers.SplitClosed
import OnlineReachabilityPreservers.OutputAverageDistinctCleaning

/-! Simultaneous split closure under the budgeted rectangle and width
construction. Use one cutoff or all finite cutoffs at once. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.SplitClosed
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {V I : Type} [LinearOrder V] [LinearOrder I]
  {half : Bool} {bound : ℕ → Prop}

def Legal (half : Bool) (bound : ℕ → Prop) (paths : I → List V) : Prop :=
  ∀ k, bound k → Free half k (Before paths)

theorem Legal.split {W J : Type} [LinearOrder W] [LinearOrder J]
    {paths : I → List V} {pieces : J → List W}
    (h : Legal half bound paths) (f : Split (Before paths) (Before pieces)) :
    Legal half bound pieces := fun k hk => Free.split (h k hk) f

theorem Legal.half_two {paths : I → List V} (h : Legal half bound paths)
    (two : ∃ k, bound k ∧ 2 ≤ k) : HalfBridgeFree (Before paths) 2 := by
  obtain ⟨k,hk,ge⟩ := two
  have a : HalfBridgeFree (Before paths) k := Free.halfFree (h k hk)
  exact fun _ d => a (d.trans ge)

theorem Legal.restrict {paths : I → List V} (h : Legal half bound paths)
    (simple : ∀ i, (paths i).Nodup) (A : Finset V) (B : Finset I) :
    Legal half bound (restrictListPaths paths A B) := by
  apply h.split
  exact ⟨Subtype.val,Subtype.val,fun _ _ a => a,
    fun {i _ _} step => restrictListPaths_step (simple i.val) step,
    fun _ _ a b => ⟨Subtype.ext a,Subtype.ext b⟩⟩

omit [LinearOrder I] in
private theorem used_mem {paths : I → List V} {i x} (h : Used (Before paths) i x) :
    x ∈ paths i := by
  obtain ⟨y,step|step⟩ := h
  · exact step.1
  · exact step.2.1

variable [Fintype I]

theorem Legal.widths {paths : I → List V} (h : Legal half bound paths)
    (simple : ∀ i, (paths i).Nodup) (D L : ℕ) :
    Legal half bound (listRegularizedPaths paths D L) := by
  let copies := splitListVertices paths D
  have vertex : Legal half bound copies := by
    apply h.split
    refine ⟨id,fun x => x.fst,monotone_id,fun {i _ _} step =>
      splitListVertices_step (width := D) (simple i) step,?_⟩
    intro i j x y a b same eq
    change i = j at same
    subst j
    have nodup : ((copies i).map (fun x => x.fst)).Nodup := by
      rw [show copies = splitListVertices paths D from rfl,splitListVertices_project]
      exact simple i
    exact ⟨rfl,List.inj_on_of_nodup_map nodup (used_mem a) (used_mem b) eq⟩
  change Legal half bound (splitListPaths copies L)
  apply vertex.split
  refine ⟨fun j => j.fst,id,block_parent_mono (fun i => (copies i).toFinset) L,?_,?_⟩
  · intro i x y step
    exact listBefore_of_sublist (paths := fun j : ListBlockIndex copies L => copies j.fst)
      (cut := splitListPaths copies L) (splitListVertices_simple paths D i.fst (simple i.fst))
      List.filter_sublist step
  · intro i j x y a b same eq
    change x = y at eq
    subst y
    exact ⟨Classical.byContradiction fun ne => splitListPaths_disjoint ne same (used_mem a) (used_mem b),rfl⟩

variable [Fintype V]

theorem Legal.relabel {paths : I → List V} (h : Legal half bound paths)
    (simple : ∀ i, (paths i).Nodup) : Legal half bound (relabelListPathsFin paths) := by
  let vIso : Fin (Fintype.card V) ≃o V := Fintype.orderIsoFinOfCardEq V rfl
  let iIso : Fin (Fintype.card I) ≃o I := Fintype.orderIsoFinOfCardEq I rfl
  let clean := relabelListPathsFin paths
  have project : (fun i => (clean i).map vIso) = fun i => paths (iIso i) := by
    funext i
    simp [clean,relabelListPathsFin,vIso,iIso,List.map_map,Function.comp_def]
  apply h.split
  refine ⟨iIso,vIso,iIso.monotone,?_,fun _ _ a b => ⟨iIso.injective a,vIso.injective b⟩⟩
  intro i u v step
  have old := listBefore_map (paths := clean) vIso (by rw [congrFun project i]; exact simple _) step
  rw [project] at old
  exact old

private theorem outputAverageWidth {M q : ℕ} (hq : 0 < q) (dense : q ≤ M) :
    let w := (2*M)/q
    2 ≤ w ∧ q/4 + M/w ≤ q ∧ 2*w*(q/4+M/w) ≤ 3*M := by
  let w := (2*M)/q
  have h2 : 2 ≤ w := (Nat.le_div_iff_mul_le hq).mpr (Nat.mul_le_mul_left 2 dense)
  have hw : 0 < w := by omega
  have next := Nat.lt_mul_div_succ (2*M) hq
  change 2*M < q*(w+1) at next
  have widthProduct : q*w ≤ 2*M := by
    simpa only [w,Nat.mul_comm] using Nat.div_mul_le_self (2*M) q
  rw [Nat.mul_succ] at next
  have lower : 4*M ≤ (3*q)*w := by
    have twice : 2*q ≤ q*w := by simpa only [Nat.mul_comm] using Nat.mul_le_mul_left q h2
    nlinarith only [next, twice]
  have copies : 4*(M/w) ≤ 3*q := by
    apply Nat.le_of_mul_le_mul_right _ hw
    calc
      _ = 4*((M/w)*w) := by ring
      _ ≤ 4*M := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
      _ ≤ _ := lower
  have quarter : 4*(q/4) ≤ q := by
    simpa only [Nat.mul_comm] using Nat.div_mul_le_self q 4
  have left : 4*w*(q/4) ≤ 2*M := by
    calc
      _ = (4*(q/4))*w := by ring
      _ ≤ q*w := Nat.mul_le_mul_right w quarter
      _ ≤ _ := widthProduct
  have right : 2*w*(M/w) ≤ 2*M := by
    simpa only [Nat.mul_assoc,Nat.mul_comm w (M/w)] using
      Nat.mul_le_mul_left 2 (Nat.div_mul_le_self M w)
  change 2 ≤ w ∧ q/4 + M/w ≤ q ∧ 2*w*(q/4+M/w) ≤ 3*M
  refine ⟨h2,by omega,?_⟩
  rw [Nat.mul_add]
  have left' : 2*w*(q/4) ≤ M := by nlinarith only [left]
  omega

private theorem restrictListPaths_mass_eq {V I : Type} [LinearOrder V]
    (paths : I → List V) (simple : ∀ i, (paths i).Nodup) (A : Finset V) (B : Finset I) :
    (∑ i : B, (restrictListPaths paths A B i).length) =
      ∑ i : B, (rectanglePaths (fun i => (paths i).toFinset) A B i).card := by
  apply sum_congr rfl
  intro i _
  have nodup : (restrictListPaths paths A B i).Nodup := restrictListPath_nodup (simple i.val) A
  rw [← List.toFinset_card_of_nodup nodup, restrictListPaths_toFinset]

private theorem clean_quarter_support {V I : Type}
    [LinearOrder V] [Fintype V] [LinearOrder I] [Fintype I]
    (paths : I → List V) (simple : ∀ i, (paths i).Nodup)
    (half : Bool) {n p : ℕ}
    (splitAllowed : let M := ∑ i, (paths i).length
      Legal half bound (listRegularizedPaths paths (2*M/n) (2*M/p)))
    (hn : 0 < n) (hp : 0 < p)
    (vertices : Fintype.card V ≤ n/4) (indices : Fintype.card I ≤ p/4)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length) :
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ Legal half bound clean ∧
      (∑ i, (paths i).length) ≤ 4*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ (∑ i, (paths i).length) ∧ listOutputAverageCaps clean := by
  let M := ∑ i, (paths i).length
  let D := (2*M)/n
  let L := (2*M)/p
  let W := ListVertexBlockIndex paths D
  let J := ListBlockIndex (splitListVertices paths D) L
  let after := listRegularizedPaths paths D L
  let Z (i : J) := (after i).toFinset
  obtain ⟨twoD, budgetV, lossV⟩ := outputAverageWidth hn dense
  obtain ⟨twoL, budgetI, lossI⟩ := outputAverageWidth hp long
  have hD : 0 < D := lt_of_lt_of_le (by decide : 0 < 2) twoD
  have hL : 0 < L := lt_of_lt_of_le (by decide : 0 < 2) twoL
  obtain ⟨rawV, rawI⟩ := regularization_list_counts paths simple hD hL
  have countV : Fintype.card W ≤ n/4 + M/D := rawV.trans (Nat.add_le_add_right vertices _)
  have countI : Fintype.card J ≤ p/4 + M/L := rawI.trans (Nat.add_le_add_right indices _)
  have vSize : Fintype.card W ≤ n := countV.trans budgetV
  have iSize : Fintype.card J ≤ p := countI.trans budgetI
  have vLoss : (D : ℝ)/4 * Fintype.card W ≤ 3*(M : ℝ)/8 := by
    have nat : 2*D*Fintype.card W ≤ 3*M := (Nat.mul_le_mul_left (2*D) countV).trans lossV
    have real : 2*(D : ℝ)*Fintype.card W ≤ 3*(M : ℝ) := by exact_mod_cast nat
    linarith only [real]
  have iLoss : (L : ℝ)/4 * Fintype.card J ≤ 3*(M : ℝ)/8 := by
    have nat : 2*L*Fintype.card J ≤ 3*M := (Nat.mul_le_mul_left (2*L) countI).trans lossI
    have real : 2*(L : ℝ)*Fintype.card J ≤ 3*(M : ℝ) := by exact_mod_cast nat
    linarith only [real]
  obtain ⟨afterMass, length, degree⟩ := regularization_list_mass_caps paths simple D L hD hL
  have afterSimple (i : J) : (after i).Nodup := listRegularizedPaths_simple paths simple D L i
  have total : (∑ i, (Z i).card) = M :=
    (sum_congr rfl (fun i _ => List.toFinset_card_of_nodup (afterSimple i))).trans afterMass
  obtain ⟨A,_,B,_,keep,minDegree,minLength⟩ := rectanglePaths_prune Z (univ : Finset W) (univ : Finset J)
    (show (0:ℝ) ≤ (D:ℝ)/4 by positivity) (show (0:ℝ) ≤ (L:ℝ)/4 by positivity)
  simp only [rectanglePaths_univ_mass, total, card_univ] at keep
  let restricted := restrictListPaths after A B
  have restrictedSimple (i : B) : (restricted i).Nodup := restrictListPath_nodup (afterSimple i.val) A
  have marks : (fun i => (restricted i).toFinset) = rectanglePaths Z A B :=
    funext (restrictListPaths_toFinset after A B)
  have mass : (∑ i : B, (restricted i).length) = ∑ i : B, (rectanglePaths Z A B i).card :=
    restrictListPaths_mass_eq after afterSimple A B
  have rowLength (i : B) : (restricted i).length = (rectanglePaths Z A B i).card :=
    (List.toFinset_card_of_nodup (restrictedSimple i)).symm.trans (congrArg Finset.card (congrFun marks i))
  have cap : listOutputAverageCaps restricted := by
    apply listOutputAverageCaps_of_widths restricted restrictedSimple D L
    · intro v
      rw [marks]
      exact ⟨minDegree v, Nat.cast_le.mpr ((rectanglePaths_degree_le Z A B v).trans (degree v.val))⟩
    · intro i
      have bound : (restricted i).length ≤ L := by
        rw [show (restricted i).length = ((after i.val).toFinset ∩ A).card from
          restrictListPath_length (afterSimple i.val) A]
        exact (card_le_card inter_subset_left).trans ((List.toFinset_card_le _).trans (length i.val))
      exact ⟨by rw [rowLength]; exact minLength i, Nat.cast_le.mpr bound⟩
  have legal : Legal half bound restricted :=
    Legal.restrict (paths := after) splitAllowed afterSimple A B
  have trivial : localOrderAdmissible false 0 restricted := by
    intro k hk
    omega
  obtain ⟨cleanSimple,_,cleanMass,cleanCaps⟩ :=
    relabelListPathsFin_spec_with_caps restricted restrictedSimple false trivial cap
  let clean := relabelListPathsFin restricted
  have cleanLegal : Legal half bound clean := legal.relabel restrictedSimple
  refine ⟨Fintype.card A, ?_, Fintype.card B, ?_, clean, cleanSimple, cleanLegal, ?_, ?_, cleanCaps⟩
  · simpa only [Fintype.card_coe] using (card_le_univ A).trans vSize
  · simpa only [Fintype.card_coe] using (card_le_univ B).trans iSize
  · unfold clean
    rw [cleanMass, mass]
    exact_mod_cast (show (M : ℝ) ≤ 4*((∑ i : B, (rectanglePaths Z A B i).card : ℕ) : ℝ) by
      linarith only [vLoss, iLoss, keep])
  · unfold clean
    rw [cleanMass, mass]
    exact (rectanglePaths_mass_le Z A B).trans_eq total


/-- The split construction retains at least 1/196 of any dense legal
simple input in both original budgets. The same witness handles all
requested cutoffs. -/
theorem dense_clean {n p : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (allowed : Legal half bound paths)
    (hn : 0 < n) (hp : 0 < p) (large : 784 * max n p < ∑ i, (paths i).length) :
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ Legal half bound clean ∧
      (∑ i, (paths i).length) ≤ 196*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ (∑ i, (paths i).length) ∧ listOutputAverageCaps clean := by
  let M := ∑ i, (paths i).length
  have low : ¬ M ≤ 392 * max n p := by unfold M; omega
  have upper : (∑ i, (paths i).length) ≤ M := le_rfl
  have count (i : Fin p) : (paths i).length ≤ n := by
    rw [← List.toFinset_card_of_nodup (simple i)]
    simpa only [Fintype.card_fin] using card_le_univ (paths i).toFinset
  have total : (∑ i, (paths i).length) ≤ p*n := (sum_le_sum (fun i _ => count i)).trans_eq (by simp)
  have doubled : M ≤ 2*(p*n) := total.trans (by omega)
  have vMax := le_max_left n p
  have iMax := le_max_right n p
  have vEnough : 4 ≤ n := by
    by_contra! few
    have bound := doubled.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left p (show n ≤ 4 by omega)))
    omega
  have iEnough : 4 ≤ p := by
    by_contra! few
    have bound := doubled.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right n (show p ≤ 4 by omega)))
    omega
  let marks (i : Fin p) := (paths i).toFinset
  have lengths (i : Fin p) : (marks i).card = (paths i).length := List.toFinset_card_of_nodup (simple i)
  obtain ⟨A,B,vBudget,iBudget,kept⟩ := rectanglePaths_quarter marks
    (by simpa only [Fintype.card_fin] using vEnough) (by simpa only [Fintype.card_fin] using iEnough)
  let quarter := restrictListPaths paths A B
  let m := ∑ i : B, (quarter i).length
  have mass : m = ∑ i : B, (rectanglePaths marks A B i).card :=
    restrictListPaths_mass_eq paths simple A B
  simp only [lengths, ← mass] at kept
  have large : M ≤ 49*m := kept
  have upperQuarter : m ≤ M := by
    rw [mass]
    exact (rectanglePaths_mass_le marks A B).trans (by simpa only [lengths] using upper)
  have quarterSimple (i : B) : (quarter i).Nodup := restrictListPath_nodup (simple i.val) A
  obtain ⟨n',vn,p',ip,clean,cleanSimple,cleanAllowed,cleanMass,cleanUpper,caps⟩ :=
    clean_quarter_support quarter quarterSimple half ((allowed.restrict simple A B).widths quarterSimple _ _) hn hp
      (by simpa only [Fintype.card_coe, Fintype.card_fin] using vBudget)
      (by simpa only [Fintype.card_coe, Fintype.card_fin] using iBudget)
      (by omega) (by omega)
  refine ⟨n',vn,p',ip,clean,cleanSimple,cleanAllowed,?_,cleanUpper.trans upperQuarter,caps⟩
  change m ≤ 4*(∑ i, (clean i).length) at cleanMass
  omega

end OnlineReachabilityPreservers.SplitClosed
