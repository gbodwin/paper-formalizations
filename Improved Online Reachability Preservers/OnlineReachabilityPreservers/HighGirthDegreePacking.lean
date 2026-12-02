import OnlineReachabilityPreservers.HighGirthAlternatingWalks
import OnlineReachabilityPreservers.IncidenceGirthCleaning

namespace OnlineReachabilityPreservers

open Finset SimpleGraph

private def boardRows {n p : ℕ} (board : Fin p → Finset (Fin n)) (i : Fin p) : List (Fin n) :=
  (board i).sort (· ≤ ·)

private instance boardAdjDecidable {n p : ℕ} (board : Fin p → Finset (Fin n)) :
    DecidableRel (pathIncidenceGraph (boardRows board)).Adj
  | .inl i, .inr v => inferInstanceAs (Decidable (v ∈ boardRows board i))
  | .inr v, .inl i => inferInstanceAs (Decidable (v ∈ boardRows board i))
  | .inl _, .inl _ => isFalse id
  | .inr _, .inr _ => isFalse id

private theorem boardRow_degree {n p : ℕ} (board : Fin p → Finset (Fin n)) (i : Fin p) :
    (pathIncidenceGraph (boardRows board)).degree (.inl i) = (board i).card := by
  change ((pathIncidenceGraph (boardRows board)).neighborFinset (.inl i)).card = _
  have neighbors : (pathIncidenceGraph (boardRows board)).neighborFinset (.inl i) =
      (board i).map ⟨Sum.inr,Sum.inr_injective⟩ := by
    ext v
    rw [SimpleGraph.mem_neighborFinset]
    cases v <;> simp [pathIncidenceGraph,boardRows,Finset.mem_map]
  rw [neighbors,Finset.card_map]

private theorem boardVertex_degree {n p : ℕ} (board : Fin p → Finset (Fin n)) (v : Fin n) :
    (pathIncidenceGraph (boardRows board)).degree (.inr v) = (occurrences board v).card := by
  change ((pathIncidenceGraph (boardRows board)).neighborFinset (.inr v)).card = _
  have neighbors : (pathIncidenceGraph (boardRows board)).neighborFinset (.inr v) =
      (occurrences board v).map ⟨Sum.inl,Sum.inl_injective⟩ := by
    ext i
    rw [SimpleGraph.mem_neighborFinset]
    cases i <;> simp [pathIncidenceGraph,boardRows,Finset.mem_map,mem_occurrences]
  rw [neighbors,Finset.card_map]

private def addIncidence {n p : ℕ} (board : Fin p → Finset (Fin n)) (i : Fin p) (v : Fin n) :
    Fin p → Finset (Fin n) := Function.update board i (insert v (board i))

private theorem mem_addIncidence {n p : ℕ} (board : Fin p → Finset (Fin n)) (i j : Fin p) (v x : Fin n) :
    x ∈ addIncidence board i v j ↔ x ∈ board j ∨ j=i ∧ x=v := by
  by_cases eq : j=i
  · subst j
    simp [addIncidence,or_comm]
  · simp [addIncidence,eq]

private theorem graph_addIncidence {n p : ℕ} (board : Fin p → Finset (Fin n)) (i : Fin p) (v : Fin n) :
    pathIncidenceGraph (boardRows (addIncidence board i v)) =
      pathIncidenceGraph (boardRows board) ⊔ SimpleGraph.edge (.inl i) (.inr v) := by
  ext a b
  cases a <;> cases b <;>
    simp [SimpleGraph.sup_adj,SimpleGraph.edge_adj,pathIncidenceGraph,boardRows,mem_addIncidence,and_comm]

private theorem occurrences_addIncidence {n p : ℕ} (board : Fin p → Finset (Fin n)) (i : Fin p) (v x : Fin n) :
    occurrences (addIncidence board i v) x =
      if x=v then insert i (occurrences board x) else occurrences board x := by
  by_cases equal : x=v
  · subst x
    ext j
    simp [mem_occurrences,mem_addIncidence,or_comm]
  · ext j
    simp [mem_occurrences,mem_addIncidence,equal]

private theorem incidence_mass_add {n p : ℕ} (board : Fin p → Finset (Fin n)) {i : Fin p} {v : Fin n}
    (absent : v ∉ board i) :
    (∑ j, (addIncidence board i v j).card) = (∑ j, (board j).card)+1 := by
  have split := sum_erase_add (s := (univ : Finset (Fin p))) (f := fun j => (board j).card) (mem_univ i)
  have splitAdded := sum_erase_add (s := (univ : Finset (Fin p)))
    (f := fun j => (addIncidence board i v j).card) (mem_univ i)
  have same : (∑ j ∈ univ.erase i, (addIncidence board i v j).card) = ∑ j ∈ univ.erase i, (board j).card :=
    sum_congr rfl fun j member => by rw [addIncidence,Function.update_of_ne (mem_erase.mp member).1]
  have atRow : (addIncidence board i v i).card = (board i).card+1 := by
    simp [addIncidence,card_insert_of_notMem absent]
  calc
    _ = (∑ j ∈ univ.erase i, (addIncidence board i v j).card)+(addIncidence board i v i).card := splitAdded.symm
    _ = _ := by rw [same,atRow,← Nat.add_assoc,split]

private theorem capped_sum_of_near_deficiency {A U : Type*} [Fintype A] [DecidableEq U]
    (embed : A ↪ U) (ball : Finset U) {cap : ℕ} (count : A → ℕ)
    (upper : ∀ a, count a≤cap) (nearby : ∀ a, count a<cap → embed a∈ball) :
    cap*(Fintype.card A-ball.card) ≤ ∑ a, count a := by
  classical
  let deficient := (univ : Finset A).filter fun a => count a<cap
  have near : deficient.map embed ⊆ ball := by
    intro s member
    obtain ⟨a,deficit,rfl⟩ := mem_map.mp member
    exact nearby a (mem_filter.mp deficit).2
  have small : deficient.card≤ball.card := by simpa only [card_map] using card_le_card near
  have fullCount : Fintype.card A-ball.card≤deficientᶜ.card := by
    rw [card_compl]
    exact Nat.sub_le_sub_left small _
  calc
    _ ≤ cap*deficientᶜ.card := Nat.mul_le_mul_left _ fullCount
    _ = ∑ _a ∈ deficientᶜ, cap := by simp [Nat.mul_comm]
    _ = ∑ a ∈ deficientᶜ, count a := by
      apply sum_congr rfl
      intro a member
      have full : cap≤count a := by simpa [deficient,not_lt] using mem_compl.mp member
      exact (le_antisymm (upper a) full).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _

private theorem exists_girth_degree_capped_paths_with_both_bounds
    (n p degree width radius : ℕ) (positive : 1≤radius) :
    ∃ paths : Fin p → List (Fin n), (∀ i, (paths i).Nodup) ∧
      (∀ i, (paths i).length≤width) ∧
      (∀ v, (occurrences (fun i => (paths i).toFinset) v).card≤degree) ∧
      ((radius+2:ℕ):ℕ∞) ≤ (pathIncidenceGraph paths).egirth ∧
      (let K := ∑ i, (paths i).length
       let ball := (max degree width+1)^radius
       let pairRounds := (radius-1)/2
       let vertexBall := min ball (width*(degree*width+1)^pairRounds)
       let rowBall := min ball (degree*(degree*width+1)^pairRounds)
       (width*p≤K ∨ degree*(n-vertexBall)≤K) ∧
         (degree*n≤K ∨ width*(p-rowBall)≤K)) := by
  classical
  let allowed (board : Fin p → Finset (Fin n)) : Prop :=
    (∀ i, (board i).card≤width) ∧ (∀ v, (occurrences board v).card≤degree) ∧
      ((radius+2:ℕ):ℕ∞) ≤ (pathIncidenceGraph (boardRows board)).egirth
  let good := (univ : Finset (Fin p → Finset (Fin n))).filter allowed
  let emptyBoard : Fin p → Finset (Fin n) := fun _ => ∅
  have emptyGraph : pathIncidenceGraph (boardRows emptyBoard) = ⊥ := by
    ext a b
    cases a <;> cases b <;> simp [pathIncidenceGraph,boardRows,emptyBoard]
  have emptyAllowed : allowed emptyBoard := by
    refine ⟨by simp [emptyBoard],?_ ,by rw [emptyGraph]; simp⟩
    intro v
    have absent : occurrences emptyBoard v = ∅ := by ext i; simp [mem_occurrences,emptyBoard]
    simp [absent]
  obtain ⟨board,permitted,maximum⟩ := exists_max_image good (fun b => ∑ i, (b i).card)
    ⟨emptyBoard,mem_filter.mpr ⟨mem_univ _,emptyAllowed⟩⟩
  obtain ⟨rowCap,vertexCap,girth⟩ := (mem_filter.mp permitted).2
  have rows : ∀ i, (boardRows board i).toFinset = board i := by intro i; ext v; simp [boardRows]
  refine ⟨boardRows board,fun i => Finset.sort_nodup _ _,by simpa [boardRows] using rowCap,
    by simpa only [rows] using vertexCap,girth,?_⟩
  simp only [boardRows,Finset.length_sort]
  let G := pathIncidenceGraph (boardRows board)
  have deficiencyNear (row : Fin p) (v : Fin n) (rowSlack : (board row).card<width)
      (vertexSlack : (occurrences board v).card<degree) : Sum.inr v ∈ shortWalkBall G (.inl row) radius := by
    by_contra far
    have absent : v ∉ board row := by
      intro present
      have adj : G.Adj (.inl row) (.inr v) := by simpa [G,pathIncidenceGraph,boardRows] using present
      exact far ((mem_shortWalkBall G).mpr ⟨.cons adj .nil,by simpa using positive⟩)
    have separation (walk : G.Walk (.inl row) (.inr v)) : radius+2≤walk.length+1 := by
      by_contra! short
      exact far ((mem_shortWalkBall G).mpr ⟨walk,by omega⟩)
    let more := addIncidence board row v
    have extension : allowed more := by
      refine ⟨?_,?_,?_⟩
      · intro i
        by_cases same : i=row
        · subst i
          simpa [more,addIncidence,card_insert_of_notMem absent] using Nat.succ_le_of_lt rowSlack
        · simpa [more,addIncidence,Function.update_of_ne same] using rowCap i
      · intro x
        change (occurrences (addIncidence board row v) x).card≤degree
        rw [occurrences_addIncidence]
        by_cases same : x=v
        · subst x
          have newRow : row ∉ occurrences board v := by simpa only [mem_occurrences] using absent
          simpa [card_insert_of_notMem newRow] using Nat.succ_le_of_lt vertexSlack
        · simpa [same] using vertexCap x
      · change ((radius+2:ℕ):ℕ∞)≤(pathIncidenceGraph (boardRows (addIncidence board row v))).egirth
        rw [graph_addIncidence]
        exact egirth_add_edge_of_walk_lengths girth separation
    have conflict := maximum more (mem_filter.mpr ⟨mem_univ _,extension⟩)
    change (∑ j, (addIncidence board row v j).card) ≤ (∑ j, (board j).card) at conflict
    rw [incidence_mass_add board absent] at conflict
    omega
  have graphDegree (s : Fin p ⊕ Fin n) : G.degree s≤max degree width := by
    cases s with
    | inl i => exact (boardRow_degree board i).le.trans ((rowCap i).trans (le_max_right _ _))
    | inr v => exact (boardVertex_degree board v).le.trans ((vertexCap v).trans (le_max_left _ _))
  have ballSize (s : Fin p ⊕ Fin n) : (shortWalkBall G s radius).card≤(max degree width+1)^radius :=
    card_shortWalkBall_le G graphDegree s radius
  let side : Fin p ⊕ Fin n → Bool := Sum.elim (fun _ => false) (fun _ => true)
  let cap : Bool → ℕ := fun b => if b then degree else width
  have opposite ⦃a b⦄ (adj : G.Adj a b) : side a ≠ side b := by
    cases a <;> cases b <;> simp_all [G,pathIncidenceGraph,side]
  have sideDegree (s : Fin p ⊕ Fin n) : G.degree s≤cap (side s) := by
    cases s with
    | inl i => exact (boardRow_degree board i).le.trans (rowCap i)
    | inr v => exact (boardVertex_degree board v).le.trans (vertexCap v)
  let depth := (radius-1)/2
  let ball (s : Fin p ⊕ Fin n) := shortWalkBall G s radius ∩ shortOddWalkBall G s depth
  have inBall {s t : Fin p ⊕ Fin n} (apart : side s ≠ side t) (near : t ∈ shortWalkBall G s radius) :
      t ∈ ball s := by
    obtain ⟨walk,short⟩ := (mem_shortWalkBall G).mp near
    have odd := (walk_length_mod_two_of_bipartition G side opposite walk).trans (ite_eq_right apart)
    refine mem_inter.mpr ⟨near,mem_shortOddWalkBall_of_walk G walk odd ?_⟩
    dsimp only [depth]
    have lengthPositive : 0<walk.length := by omega
    omega
  have smallBall (s : Fin p ⊕ Fin n) :
      (ball s).card≤min ((max degree width+1)^radius) (cap (side s)*(degree*width+1)^depth) := by
    refine le_min ((card_le_card inter_subset_left).trans (ballSize s)) ?_
    apply (card_le_card inter_subset_right).trans
    simpa only [cap, Bool.false_eq_true, ↓reduceIte, Nat.mul_comm width degree] using
      card_shortOddWalkBall_le_of_bipartition G side cap opposite sideDegree s depth
  constructor
  · by_cases rowsFull : ∀ i, (board i).card=width
    · exact Or.inl (by simp [rowsFull,Nat.mul_comm])
    push Not at rowsFull
    obtain ⟨row,notFull⟩ := rowsFull
    have rowSlack : (board row).card<width := lt_of_le_of_ne (rowCap row) notFull
    have mass := capped_sum_of_near_deficiency ⟨Sum.inr,Sum.inr_injective⟩ (ball (.inl row))
      (fun v => (occurrences board v).card) vertexCap fun v slack =>
        inBall (show false ≠ true by decide) (deficiencyNear row v rowSlack slack)
    rw [Fintype.card_fin,sum_occurrences] at mass
    exact Or.inr ((Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (smallBall (.inl row)) _)).trans mass)
  · by_cases verticesFull : ∀ v, (occurrences board v).card=degree
    · exact Or.inl (by rw [← sum_occurrences board]; simp [verticesFull,Nat.mul_comm])
    push Not at verticesFull
    obtain ⟨v,notFull⟩ := verticesFull
    have vertexSlack : (occurrences board v).card<degree := lt_of_le_of_ne (vertexCap v) notFull
    have reverseNear (row : Fin p) (rowSlack : (board row).card<width) :
        Sum.inl row ∈ shortWalkBall G (.inr v) radius := by
      obtain ⟨walk,length⟩ := (mem_shortWalkBall G).mp (deficiencyNear row v rowSlack vertexSlack)
      exact (mem_shortWalkBall G).mpr ⟨walk.reverse,by simpa using length⟩
    have mass := capped_sum_of_near_deficiency ⟨Sum.inl,Sum.inl_injective⟩ (ball (.inr v))
      (fun row => (board row).card) rowCap fun row slack =>
        inBall (show true ≠ false by decide) (reverseNear row slack)
    rw [Fintype.card_fin] at mass
    exact Or.inr ((Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (smallBall (.inr v)) _)).trans mass)

/-- In a maximal finite high-girth incidence board, if one side has a
deficient label, all deficiencies on the other side lie in one walk ball.
The degree and row-length upper caps hold throughout. -/
theorem exists_girth_degree_capped_paths (n p degree width radius : ℕ) (positive : 1≤radius) :
    ∃ paths : Fin p → List (Fin n), (∀ i, (paths i).Nodup) ∧
      (∀ i, (paths i).length≤width) ∧
      (∀ v, (occurrences (fun i => (paths i).toFinset) v).card≤degree) ∧
      ((radius+2:ℕ):ℕ∞) ≤ (pathIncidenceGraph paths).egirth ∧
      (let K := ∑ i, (paths i).length
       let ball := (max degree width+1)^radius
       (width*p≤K ∨ degree*(n-ball)≤K) ∧ (degree*n≤K ∨ width*(p-ball)≤K)) := by
  obtain ⟨paths,simple,length,degrees,girth,kept⟩ :=
    exists_girth_degree_capped_paths_with_both_bounds n p degree width radius positive
  refine ⟨paths,simple,length,degrees,girth,?_⟩
  exact ⟨kept.1.imp id (fun mass =>
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (min_le_left _ _) _)).trans mass),
    kept.2.imp id (fun mass =>
      (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (min_le_left _ _) _)).trans mass)⟩

/-- At odd radius `2*depth+1`, use the cap on the starting side
for the initial step and the product of caps for every two-step round. -/
theorem exists_girth_degree_capped_paths_alternating (n p degree width depth : ℕ) :
    ∃ paths : Fin p → List (Fin n), (∀ i, (paths i).Nodup) ∧
      (∀ i, (paths i).length≤width) ∧
      (∀ v, (occurrences (fun i => (paths i).toFinset) v).card≤degree) ∧
      ((2*depth+3:ℕ):ℕ∞) ≤ (pathIncidenceGraph paths).egirth ∧
      (let K := ∑ i, (paths i).length
       let vertexBall := width*(degree*width+1)^depth
       let rowBall := degree*(degree*width+1)^depth
       (width*p≤K ∨ degree*(n-vertexBall)≤K) ∧ (degree*n≤K ∨ width*(p-rowBall)≤K)) := by
  obtain ⟨paths,simple,length,degrees,girth,kept⟩ :=
    exists_girth_degree_capped_paths_with_both_bounds n p degree width (2*depth+1) (by omega)
  have rounds : (2*depth+1-1)/2=depth := by omega
  dsimp only at kept
  rw [rounds] at kept
  refine ⟨paths,simple,length,degrees,girth,?_⟩
  exact ⟨kept.1.imp id (fun mass =>
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (min_le_right _ _) _)).trans mass),
    kept.2.imp id (fun mass =>
      (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (min_le_right _ _) _)).trans mass)⟩

end OnlineReachabilityPreservers
