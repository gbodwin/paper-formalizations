import OnlineReachabilityPreservers.HalfSixRowColumnColoring

/-! Choose a color separately in each row and column using incidence weights. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

private theorem exists_largest_weighted_fiber {X Y : Type*} [DecidableEq X] [DecidableEq Y] [Fintype Y]
    [Nonempty Y] (support : Finset X) (tag : X → Y) (weight : X → ℕ) :
    ∃ chosen : Y, (∑ x ∈ support, weight x) ≤
      Fintype.card Y * (∑ x ∈ support.filter (fun x => tag x = chosen), weight x) := by
  classical
  let score (y : Y) := ∑ x ∈ support.filter (fun x => tag x = y), weight x
  obtain ⟨best, _, largest⟩ := exists_max_image (univ : Finset Y) score univ_nonempty
  refine ⟨best, ?_⟩
  calc
    (∑ x ∈ support, weight x) = ∑ y : Y, score y := by
      simpa only [score, filter_true, mem_univ] using
        (sum_fiberwise_eq_sum_filter support univ tag weight).symm
    _ ≤ ∑ _ : Y, score best := sum_le_sum fun y _ => largest y (mem_univ y)
    _ = _ := by simp [score]

/-- Variable local color counts can be charged incidence by incidence.
A row weight times its color count and a column weight times its color count
must fit their respective caps. -/
theorem exists_halfSixInterval_cover_of_weighted_row_column_coloring {n p Q W : ℕ}
    (paths : Fin p → List (Fin n)) (a q : Fin p → ℕ) (b w : Fin n → ℕ)
    (rowPositive : ∀ i, 0 < a i) (columnPositive : ∀ x, 0 < b x)
    (rowCap : ∀ i, a i * q i ≤ Q) (columnCap : ∀ x, b x * w x ≤ W)
    (rowColor : ∀ i, Fin n → Fin (a i)) (columnColor : ∀ x, Fin p → Fin (b x))
    (rowProper : ∀ {i x y}, {(i,x),(i,y)} ∈ halfSixRowColumnPairs paths →
      x ≠ y → rowColor i x ≠ rowColor i y)
    (columnProper : ∀ {x i j}, {(i,x),(j,x)} ∈ halfSixRowColumnPairs paths →
      i ≠ j → columnColor x i ≠ columnColor x j) :
    let cells := pieceIncidences paths univ
    ∃ deleted ⊆ cells, HalfSixIntervalTriangleIncidenceCover paths deleted ∧
      (∑ i, ∑ x ∈ (paths i).toFinset, q i * w x) ≤
        (Q * W) * (cells.card - deleted.card) := by
  classical
  let raw (i : Fin p) := (paths i).toFinset
  have rowChoice (i : Fin p) : ∃ pick : Fin (a i), (∑ x ∈ raw i, w x) ≤ a i *
      (∑ x ∈ (raw i).filter (fun x => rowColor i x = pick), w x) := by
    let available : Nonempty (Fin (a i)) := ⟨⟨0, rowPositive i⟩⟩
    simpa only [Fintype.card_fin] using exists_largest_weighted_fiber (raw i) (rowColor i) w
  choose rowPick rowBest using rowChoice
  let inRows (i : Fin p) := (raw i).filter fun x => rowColor i x = rowPick i
  let inColumns (x : Fin n) := univ.filter fun i => x ∈ inRows i
  have columnChoice (x : Fin n) : ∃ pick : Fin (b x), (inColumns x).card ≤ b x *
      ((inColumns x).filter (fun i => columnColor x i = pick)).card := by
    let available : Nonempty (Fin (b x)) := ⟨⟨0, columnPositive x⟩⟩
    simpa only [Fintype.card_fin, sum_const_nat, Nat.mul_one] using
      exists_largest_weighted_fiber (inColumns x) (columnColor x) (fun _ => (1 : ℕ))
  choose columnPick columnBest using columnChoice
  let remaining (x : Fin n) := (inColumns x).filter fun i => columnColor x i = columnPick x
  let cells := pieceIncidences paths univ
  let keep := cells.filter fun e => e.1 ∈ remaining e.2
  have keepSub : keep ⊆ cells := filter_subset _ _
  let deleted := cells \ keep
  have keepAt {i : Fin p} {x : Fin n} : (i, x) ∈ keep ↔ i ∈ remaining x := by
    constructor
    · exact fun on => (mem_filter.mp on).2
    · intro on
      have inRow := (mem_filter.mp (mem_filter.mp on).1).2
      have inPath := List.mem_toFinset.mp (mem_filter.mp inRow).1
      exact mem_filter.mpr ⟨mem_pieceIncidences.mpr ⟨mem_univ _, inPath⟩, on⟩
  have fiberSize (x : Fin n) : (keep.filter fun e => e.2 = x).card = (remaining x).card := by
    classical
    let embed : Fin p ↪ Fin p × Fin n := ⟨fun i => (i, x), fun _ _ eq => congrArg Prod.fst eq⟩
    rw [show keep.filter (fun e => e.2 = x) = (remaining x).map embed from by
      ext e
      rcases e with ⟨i, y⟩
      constructor
      · intro on
        obtain ⟨cell, same⟩ := mem_filter.mp on
        change y = x at same
        subst y
        exact mem_map.mpr ⟨i, keepAt.mp cell, rfl⟩
      · intro on
        obtain ⟨j, stays, eq⟩ := mem_map.mp on
        change (j, x) = (i, y) at eq
        cases eq
        exact mem_filter.mpr ⟨keepAt.mpr stays, rfl⟩,
      card_map]
  have keepCount : ∑ x, (remaining x).card = keep.card := by
    calc
      _ = ∑ x, (keep.filter fun e => e.2 = x).card := sum_congr rfl fun x _ => (fiberSize x).symm
      _ = _ := (card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ)
        (fun _ _ => mem_univ _)).symm
  have swapped : (∑ i, ∑ x ∈ inRows i, w x) = ∑ x, (inColumns x).card * w x := by
    have perRow (i : Fin p) : (∑ x ∈ inRows i, w x) =
        ∑ x : Fin n, if x ∈ inRows i then w x else 0 := by
      rw [← sum_filter]
      simp
    have perColumn (x : Fin n) : (∑ i : Fin p, if x ∈ inRows i then w x else 0) =
        (inColumns x).card * w x := by
      rw [← sum_filter]
      simp [inColumns]
    simp only [perRow, sum_comm (s := (univ : Finset (Fin p))) (t := (univ : Finset (Fin n))), perColumn]
  have rowBound (i : Fin p) : (∑ x ∈ raw i, q i * w x) ≤ Q * (∑ x ∈ inRows i, w x) := by
    rw [← mul_sum]
    calc
      _ ≤ q i * (a i * (∑ x ∈ inRows i, w x)) := Nat.mul_le_mul_left _ (rowBest i)
      _ = a i * q i * (∑ x ∈ inRows i, w x) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (rowCap i)
  have colBound (x : Fin n) : (inColumns x).card * w x ≤ W * (remaining x).card := calc
    _ ≤ (b x * (remaining x).card) * w x := Nat.mul_le_mul_right _ (columnBest x)
    _ = b x * w x * (remaining x).card := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (columnCap x)
  have keptMass : (∑ i, ∑ x ∈ raw i, q i * w x) ≤ (Q * W) * keep.card := calc
    _ ≤ ∑ i, Q * (∑ x ∈ inRows i, w x) := sum_le_sum fun i _ => rowBound i
    _ = Q * ∑ x, (inColumns x).card * w x := by rw [← mul_sum, swapped]
    _ ≤ Q * ∑ x, W * (remaining x).card :=
      Nat.mul_le_mul_left _ (sum_le_sum fun x _ => colBound x)
    _ = _ := by rw [← mul_sum, keepCount, mul_assoc]
  refine ⟨deleted, sdiff_subset, halfSixIntervalTriangleIncidenceCover_of_hits_row_column_pairs paths
    deleted ?_, ?_⟩
  · intro pair member
    have position := halfSixRowColumnPairs_card_and_position member
    obtain ⟨x,y,different,rfl⟩ := card_eq_two.mp position.1
    have xCell : x ∈ ({x,y} : Finset _) := by simp
    have yCell : y ∈ ({x,y} : Finset _) := by simp
    have support := halfSixRowColumnPairs_supported member
    have exclusive (left : x ∈ keep) (right : y ∈ keep) : False := by
      rcases x with ⟨i,v⟩
      rcases y with ⟨j,z⟩
      have leftRow := (mem_filter.mp (mem_filter.mp (keepAt.mp left)).1).2
      have rightRow := (mem_filter.mp (mem_filter.mp (keepAt.mp right)).1).2
      have leftCol := (mem_filter.mp (keepAt.mp left)).2
      have rightCol := (mem_filter.mp (keepAt.mp right)).2
      rcases position.2 _ xCell _ yCell with eq | eq
      · change i = j at eq
        subst j
        exact rowProper member (fun eq => different (congrArg (fun z => (i,z)) eq))
          ((mem_filter.mp leftRow).2.trans (mem_filter.mp rightRow).2.symm)
      · change v = z at eq
        subst z
        exact columnProper member (fun eq => different (congrArg (fun i => (i,v)) eq))
          (leftCol.trans rightCol.symm)
    by_cases xKeeps : x ∈ keep
    · exact ⟨y, mem_inter.mpr ⟨yCell, mem_sdiff.mpr ⟨support yCell, exclusive xKeeps⟩⟩⟩
    · exact ⟨x, mem_inter.mpr ⟨xCell, mem_sdiff.mpr ⟨support xCell, xKeeps⟩⟩⟩
  · have split : deleted.card + keep.card = cells.card := by
      change (cells \ keep).card + keep.card = cells.card
      rw [card_sdiff_of_subset keepSub, Nat.sub_add_cancel (card_le_card keepSub)]
    have exactMass : cells.card - deleted.card = keep.card := by omega
    rw [exactMass]
    exact keptMass

/-- A lower bound on the total weighted incidence mass pays for
output-average cleaning. Row or column color counts can vary locally. -/
theorem regularization_list_output_average_half_six_of_weighted_row_column_coloring
    {n p Q W r : ℕ} (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (a q : Fin p → ℕ) (b w : Fin n → ℕ) (Qpos : 0 < Q) (Wpos : 0 < W)
    (rowPositive : ∀ i, 0 < a i) (columnPositive : ∀ x, 0 < b x)
    (rowCap : ∀ i, a i * q i ≤ Q) (columnCap : ∀ x, b x * w x ≤ W)
    (rowColor : ∀ i, Fin n → Fin (a i)) (columnColor : ∀ x, Fin p → Fin (b x))
    (rowProper : ∀ {i x y}, {(i,x),(i,y)} ∈ halfSixRowColumnPairs (removeOppositeIntersections paths) →
      x ≠ y → rowColor i x ≠ rowColor i y)
    (columnProper : ∀ {x i j}, {(i,x),(j,x)} ∈ halfSixRowColumnPairs (removeOppositeIntersections paths) →
      i ≠ j → columnColor x i ≠ columnColor x j)
    (weighted : (Q * W) * (∑ i, (paths i).length) ≤
      r * ∑ i, ∑ x ∈ (removeOppositeIntersections paths i).toFinset, q i * w x) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q' ≤ p, ∃ clean : Fin q' → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (392 * r) * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  let pruned := removeOppositeIntersections paths
  let M := ∑ i, (paths i).length
  let K := ∑ i, (pruned i).length
  have simplePruned (i : Fin p) : (pruned i).Nodup :=
    (removeOppositeIntersections_sublist paths i).nodup (simple i)
  obtain ⟨deleted, occupied, cover, mass⟩ :=
    exists_halfSixInterval_cover_of_weighted_row_column_coloring pruned a q b w
      rowPositive columnPositive rowCap columnCap rowColor columnColor
      (fun {_ _ _} => rowProper) (fun {_ _ _} => columnProper)
  change _ ≤ (Q * W) * ((pieceIncidences pruned univ).card - deleted.card) at mass
  rw [pieceIncidences_card simplePruned] at mass
  change _ ≤ (Q * W) * (K - deleted.card) at mass
  have fit : deleted.card ≤ K :=
    (card_le_card occupied).trans_eq (pieceIncidences_card simplePruned univ)
  have retained : M ≤ r * (K - deleted.card) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos Qpos Wpos)
    exact weighted.trans ((Nat.mul_le_mul_left r mass).trans_eq (by ring))
  apply regularization_list_output_average_half_six_of_interval_triangle_cover (r := r)
    paths simple free hn hp dense long deleted cover
  dsimp only
  rw [inter_eq_right.mpr occupied]
  change M + r * deleted.card ≤ r * K
  calc
    _ ≤ r * (K - deleted.card) + r * deleted.card := Nat.add_le_add_right retained _
    _ = _ := by rw [← Nat.mul_add, Nat.sub_add_cancel fit]

/-- The weighted coloring criterion also preserves distinct nonempty
output for distinct nonempty input. -/
theorem regularization_literal_output_average_half_six_of_weighted_row_column_coloring
    {n p Q W r : ℕ} (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i ≠ [] ∧ (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length)
    (a q : Fin p → ℕ) (b w : Fin n → ℕ) (Qpos : 0 < Q) (Wpos : 0 < W)
    (rowPositive : ∀ i, 0 < a i) (columnPositive : ∀ x, 0 < b x)
    (rowCap : ∀ i, a i * q i ≤ Q) (columnCap : ∀ x, b x * w x ≤ W)
    (rowColor : ∀ i, Fin n → Fin (a i)) (columnColor : ∀ x, Fin p → Fin (b x))
    (rowProper : ∀ {i x y}, {(i,x),(i,y)} ∈ halfSixRowColumnPairs (removeOppositeIntersections paths) →
      x ≠ y → rowColor i x ≠ rowColor i y)
    (columnProper : ∀ {x i j}, {(i,x),(j,x)} ∈ halfSixRowColumnPairs (removeOppositeIntersections paths) →
      i ≠ j → columnColor x i ≠ columnColor x j)
    (weighted : (Q * W) * (∑ i, (paths i).length) ≤
      r * ∑ i, ∑ x ∈ (removeOppositeIntersections paths i).toFinset, q i * w x) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q' ≤ p, ∃ clean : Fin q' → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 6 ∧
      M ≤ (7056 * r) * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨v, vFit, q', qFit, clean, injective, live, simple, allowed, retained, upper, caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention
      (half := true) (retention := 392 * r) paths distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense
      (fun long => regularization_list_output_average_half_six_of_weighted_row_column_coloring
        paths (fun i => (valid i).2) free hn hp dense long a q b w Qpos Wpos
        rowPositive columnPositive rowCap columnCap rowColor columnColor
        (fun {_ _ _} => rowProper) (fun {_ _ _} => columnProper) weighted)
  rw [show 18 * (392 * r) = 7056 * r by ring] at retained
  exact ⟨v, vFit, q', qFit, clean, injective, fun i => ⟨live i, simple i⟩,
    allowed, retained, upper, caps⟩

end OnlineReachabilityPreservers
