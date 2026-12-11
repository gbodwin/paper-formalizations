import OnlineReachabilityPreservers.HalfSixBudgetedDegree

/-! Two-sided degree control at the original half-six averages. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers
open Finset
local notation "Before" => SourceAudit.BeforeIn

section
variable {V : Type} [LinearOrder V] [Fintype V] {p : ℕ}

private def loadAt (rows : Fin p → List V) (v : V) : ℕ :=
  (occurrences (fun i => (rows i).toFinset) v).card

private theorem sum_load (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup) :
    (∑ v, loadAt rows v) = ∑ i, (rows i).length := by
  simpa only [loadAt,List.toFinset_card_of_nodup (simple _)] using
    sum_occurrences (fun i => (rows i).toFinset)

omit [Fintype V] in
private theorem restrict_load (rows : Fin p → List V) (A : Finset V) (v : A) :
    loadAt (fun i => restrictListPath (rows i) A) v = loadAt rows v.val := by
  unfold loadAt
  congr 1
  ext i
  simp only [mem_occurrences,List.mem_toFinset,mem_restrictListPath]

omit [Fintype V] in
private theorem restrict_sum (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup)
    (A : Finset V) :
    (∑ i, (restrictListPath (rows i) A).length) = ∑ v ∈ A, loadAt rows v := by
  rw [← sum_load (fun i => restrictListPath (rows i) A) (fun i => restrictListPath_nodup (simple i) A)]
  simp_rw [restrict_load]
  exact A.sum_coe_sort _

omit [Fintype V] in
private theorem restrict_free (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6) (A : Finset V) :
    HalfBridgeFree (Before (fun i => restrictListPath (rows i) A)) 6 := by
  have sub (i : Fin p) : ((restrictListPath (rows i) A).map Subtype.val).Sublist (rows i) := by
    rw [restrictListPath_map]
    exact List.filter_sublist
  intro k hk bridge late
  let old := bridge.mapVertices Subtype.val Subtype.val_injective
    (fun i _ _ step => listBefore_of_sublist (simple i) (sub i)
      (listBefore_map (paths := fun i => restrictListPath (rows i) A) Subtype.val ((sub i).nodup (simple i)) step))
  exact free hk old late

end

/-- A degree-regular projected subfamily at the input averages, allowing
unused row indices. The vertices are exactly the surviving labels. -/
def HalfSixDegreeWitness {n p : ℕ} (rows : Fin p → List (Fin n)) (M K : ℕ) : Prop :=
  ∃ (W : Type) (_ord : LinearOrder W) (_fin : Fintype W) (project : W → Fin n)
      (out : Fin p → List W),
    Fintype.card W ≤ n ∧ (∀ i, ((out i).map project).Sublist (rows i)) ∧
    (∀ i, (out i).Nodup) ∧ HalfBridgeFree (Before out) 6 ∧
    (∀ ⦃i j x y⦄, i ≠ j → x ∈ out i → x ∈ out j → y ∈ out i → y ∈ out j → x = y) ∧
    (∀ z, let d := (occurrences (fun i => (out i).toFinset) z).card
          M ≤ 4 * n * d ∧ n * d ≤ 4 * M) ∧ K ≤ ∑ i, (out i).length

private theorem witness_on {n p M K : ℕ} {W : Type} [LinearOrder W] [Fintype W]
    {rows : Fin p → List (Fin n)} (copies : Fin p → List W) (project : W → Fin n)
    (sub : ∀ i, ((copies i).map project).Sublist (rows i))
    (simple : ∀ i, (copies i).Nodup) (free : HalfBridgeFree (Before copies) 6)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ copies i → x ∈ copies j → y ∈ copies i → y ∈ copies j → x = y)
    (A : Finset W) (fit : A.card ≤ n)
    (caps : ∀ z ∈ A, M ≤ 4 * n * loadAt copies z ∧ n * loadAt copies z ≤ 4 * M)
    (mass : K ≤ ∑ z ∈ A, loadAt copies z) : HalfSixDegreeWitness rows M K := by
  refine ⟨A,inferInstance,inferInstance,fun z => project z.val,fun i => restrictListPath (copies i) A,
    by simpa using fit,?_,fun i => restrictListPath_nodup (simple i) A,
    restrict_free copies simple free A,?_,?_,by rwa [restrict_sum copies simple]⟩
  · intro i
    have inside : ((restrictListPath (copies i) A).map Subtype.val).Sublist (copies i) := by
      rw [restrictListPath_map]
      exact List.filter_sublist
    simpa only [List.map_map,Function.comp_def] using ((inside.map project).trans (sub i))
  · intro i j x y ne a b c d
    exact Subtype.ext (unique ne (mem_restrictListPath.mp a) (mem_restrictListPath.mp b)
      (mem_restrictListPath.mp c) (mem_restrictListPath.mp d))
  · intro z
    change M ≤ 4 * n * loadAt (fun i => restrictListPath (copies i) A) z ∧
      n * loadAt (fun i => restrictListPath (copies i) A) z ≤ 4 * M
    rw [restrict_load]
    exact caps _ z.property

private theorem heavy_witness {n p M D : ℕ} {rows : Fin p → List (Fin n)}
    (paths : Fin p → List (Fin n)) (sub : ∀ i, (paths i).Sublist (rows i))
    (simple : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j → y ∈ paths i → y ∈ paths j → x = y)
    (hn : 0 < n) (pos : 0 < D) (width : D = 4 * M / n) (bottom : 3 * M ≤ n * D)
    (upper : (∑ i, (paths i).length) ≤ M) :
    let H := ∑ v ∈ univ.filter (fun v => D < loadAt paths v), loadAt paths v
    ∃ K, H ≤ 80 * K ∧ HalfSixDegreeWitness rows M K := by
  intro H
  let A := univ.filter (fun v => D < loadAt paths v)
  let high (i : Fin p) := restrictListPath (paths i) A
  have nd (i) : (high i).Nodup := restrictListPath_nodup (simple i) A
  have mass : (∑ i, (high i).length) = H := restrict_sum paths simple A
  have large : A.card * D ≤ H := by
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum fun v h => (mem_filter.mp h).2.le
  have small : H ≤ M :=
    (sum_le_sum_of_subset (subset_univ A)).trans ((sum_load paths simple).le.trans upper)
  obtain ⟨size,copies,project,nd',ok,linear,cap,lower,count⟩ :=
    exists_half_six_degree_split_of_unique high nd (restrict_free paths simple free A)
      (fun {_ _ _ _} ne a b c d => Subtype.ext (unique ne (mem_restrictListPath.mp a)
        (mem_restrictListPath.mp b) (mem_restrictListPath.mp c) (mem_restrictListPath.mp d))) pos
  let W := Σₗ v : A, Fin (size v)
  rw [mass] at lower count
  have budget : Fintype.card W * D ≤ 3 * H := by
    have card : Fintype.card W ≤ A.card + 2 * (H / D) := by
      simpa only [W,Fintype.card_lex,Fintype.card_sigma,Fintype.card_fin,Fintype.card_coe] using count
    refine (Nat.mul_le_mul_right D card).trans ?_
    rw [Nat.add_mul,Nat.mul_assoc]
    have := Nat.div_mul_le_self H D
    omega
  have fit : Fintype.card W ≤ n :=
    Nat.le_of_mul_le_mul_right (budget.trans ((Nat.mul_le_mul_left 3 small).trans bottom)) pos
  let good (z : W) := M ≤ 4 * n * loadAt copies z
  let B := univ.filter good
  let C := univ.filter (fun z => ¬ good z)
  have loss : 16 * (∑ z ∈ C, loadAt copies z) ≤ 3 * H := by
    rw [mul_sum]
    refine le_trans (b := ∑ _z ∈ C, D) (sum_le_sum ?_) ?_
    · intro z h
      have low : 4 * n * loadAt copies z < M := Nat.lt_of_not_ge (mem_filter.mp h).2
      rw [width,Nat.le_div_iff_mul_le hn]
      nlinarith only [low]
    rw [sum_const,smul_eq_mul]
    exact (Nat.mul_le_mul_right _ (card_le_univ C)).trans budget
  have split : (∑ z ∈ B, loadAt copies z) + (∑ z ∈ C, loadAt copies z) =
      ∑ i, (copies i).length :=
    (sum_filter_add_sum_filter_not univ good _).trans (sum_load copies nd')
  refine ⟨∑ z ∈ B, loadAt copies z,?_,witness_on copies (fun z : W => z.fst.val) ?_ nd' ok
    linear B ((card_le_univ B).trans fit) ?_ le_rfl⟩
  · linarith only [split,lower,loss]
  · intro i
    have inside : ((high i).map Subtype.val).Sublist (paths i) := by
      unfold high
      rw [restrictListPath_map]
      exact List.filter_sublist
    simpa only [List.map_map,Function.comp_def] using
      (((project i).map Subtype.val).trans inside).trans (sub i)
  · intro z hz
    refine ⟨(mem_filter.mp hz).2,(Nat.mul_le_mul_left n (cap z)).trans ?_⟩
    rw [width]
    exact Nat.mul_div_le _ _

/-- Both degree caps at the original averages for every simple half-six-free
indexed family of mass at least the positive label budget. -/
theorem exists_half_six_original_degree_bounds {n p : ℕ} (rows : Fin p → List (Fin n))
    (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6)
    (hn : 0 < n) (dense : n ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ K, M + 2 * (univ.filter fun i => rows i ≠ []).card ≤ 324 * K ∧
      HalfSixDegreeWitness rows M K := by
  intro M
  change n ≤ M at dense
  let D := 4 * M / n
  have pos : 0 < D := Nat.div_pos (by omega) hn
  have bottom : 3 * M ≤ n * D := by
    have eq := Nat.mod_add_div (4*M) n
    have small := Nat.mod_lt (4*M) hn
    unfold D
    omega
  let paths := removeOppositeIntersections rows
  have sub := removeOppositeIntersections_sublist rows
  have nd (i) : (paths i).Nodup := (sub i).nodup (simple i)
  have ok : HalfBridgeFree (Before paths) 6 := removeOppositeIntersections_halfFree simple free
  have unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j → y ∈ paths i → y ∈ paths j → x = y :=
    fun {_ _ _ _} ne => removeOppositeIntersections_unique simple free (by decide) ne
  have credit := removeOppositeIntersections_mass_with_nonempty_paths simple free (by decide)
  change M + (univ.filter fun i => rows i ≠ []).card ≤ 2 * (∑ i, (paths i).length) at credit
  have upper : (∑ i, (paths i).length) ≤ M := sum_le_sum fun i _ => (sub i).length_le
  obtain ⟨K,high,heavy⟩ := heavy_witness paths sub nd ok unique hn pos rfl bottom upper
  let light := univ.filter fun v => ¬ D < loadAt paths v
  let good (v : Fin n) := M ≤ 4 * n * loadAt paths v
  let B := light.filter good
  let C := light.filter fun v => ¬ good v
  let L := ∑ z ∈ B, loadAt paths z
  have ordinary : HalfSixDegreeWitness rows M L := by
    refine witness_on paths id (fun i => by simpa only [List.map_id] using sub i) nd ok unique B
      (by simpa using card_le_univ B) ?_ le_rfl
    intro v h
    obtain ⟨on,lower⟩ := mem_filter.mp h
    have bounded : loadAt paths v ≤ D := le_of_not_gt (mem_filter.mp on).2
    exact ⟨lower,(Nat.mul_le_mul_left n bounded).trans (Nat.mul_div_le _ _)⟩
  have loss : 4 * (∑ z ∈ C, loadAt paths z) ≤ M := by
    apply Nat.le_of_mul_le_mul_left _ hn
    rw [← Nat.mul_assoc,Nat.mul_comm n 4,mul_sum]
    refine le_trans (b := ∑ _z ∈ C, M) (sum_le_sum ?_) ?_
    · intro z h
      exact (Nat.lt_of_not_ge (mem_filter.mp h).2).le
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (by simpa only [Fintype.card_fin] using card_le_univ C)
  have split : (∑ v ∈ univ.filter (fun v => D < loadAt paths v), loadAt paths v) +
      (L + ∑ z ∈ C, loadAt paths z) = ∑ i, (paths i).length := by
    have lightSum : L + (∑ z ∈ C, loadAt paths z) = ∑ z ∈ light, loadAt paths z :=
      sum_filter_add_sum_filter_not light good _
    rw [lightSum]
    exact (sum_filter_add_sum_filter_not univ (fun v => D < loadAt paths v) _).trans (sum_load paths nd)
  rcases le_total K L with le | le
  · exact ⟨L,by omega,ordinary⟩
  · exact ⟨K,by omega,heavy⟩

end OnlineReachabilityPreservers
