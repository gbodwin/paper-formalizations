import OnlineReachabilityPreservers.HalfSixLateRowOrder

/-! Separate the two terminal roles by blocks of possible river arrivals. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn

private theorem cut_fiber {B : Type*} [Fintype B] [DecidableEq B] {x y : B} (ne : x ≠ y) :
    Fintype.card (B → Bool) = 4 * #{f : B → Bool | f x = true ∧ f y = false} := by
  let flip (b : B) (f : B → Bool) (z : B) := if z = b then !(f z) else f z
  have inv (b : B) : Function.Involutive (flip b) := by
    intro f
    funext z
    by_cases h : z = b <;> simp [flip,h]
  let U := (univ : Finset (B → Bool))
  let T := U.filter fun f => f x = true
  have twice : U.card = 2 * T.card := by
    have eq : (U.filter fun f => ¬ f x = true).card = T.card := by
      apply card_bij' (fun f _ => flip x f) (fun f _ => flip x f)
      · intro f hf
        simp [U] at hf
        simp [T,U,flip,hf]
      · intro f hf
        simp [T,U] at hf
        simp [U,flip,hf]
      · exact fun f _ => inv x f
      · exact fun f _ => inv x f
    have total := card_filter_add_card_filter_not (s := U) (fun f => f x = true)
    change T.card + _ = _ at total
    omega
  have eq : (T.filter fun f => ¬ f y = false).card = (T.filter fun f => f y = false).card := by
    apply card_bij' (fun f _ => flip y f) (fun f _ => flip y f)
    · intro f hf
      simp [T,U] at hf
      simp [T,U,flip,ne,hf]
    · intro f hf
      simp [T,U] at hf
      simp [T,U,flip,ne,hf]
    · exact fun f _ => inv y f
    · exact fun f _ => inv y f
  have total := card_filter_add_card_filter_not (s := T) (fun f => f y = false)
  rw [eq] at total
  have size : U.card = Fintype.card (B → Bool) := card_univ
  have same : (T.filter fun f => f y = false) =
      (U.filter fun f => f x = true ∧ f y = false) := filter_filter ..
  rw [same] at total
  change Fintype.card (B → Bool) = 4 * (U.filter fun f => f x = true ∧ f y = false).card
  omega

/-- Either both indices agree, or a single directed cut separates them.
The selected alternative applies uniformly across all retained points. -/
theorem exists_fifth_equal_or_cut {A B : Type*} [Fintype B] [DecidableEq B]
    (s : Finset A) (a b : A → B) :
    ∃ t ⊆ s, s.card ≤ 5 * t.card ∧
      ((∀ i ∈ t, a i = b i) ∨ (∀ i ∈ t, ∀ j ∈ t, a i ≠ b j)) := by
  let same := s.filter fun i => a i = b i
  by_cases big : s.card ≤ 5 * same.card
  · exact ⟨same,filter_subset ..,big,.inl fun _ hi => (mem_filter.mp hi).2⟩
  let rest := s.filter fun i => ¬ a i = b i
  let cut (f : B → Bool) := rest.filter fun i => f (a i) = true ∧ f (b i) = false
  obtain ⟨f,_,best⟩ := exists_max_image univ (fun f => (cut f).card) univ_nonempty
  let m := Fintype.card (B → Bool)
  have pos : 0 < m := Fintype.card_pos
  have bound : rest.card * m ≤ (4 * (cut f).card) * m := calc
    _ = ∑ _ ∈ rest, m := by simp
    _ = ∑ i ∈ rest, 4 * ∑ g : B → Bool, if g (a i) = true ∧ g (b i) = false then 1 else 0 := by
      apply sum_congr rfl
      intro i hi
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
      exact cut_fiber (mem_filter.mp hi).2
    _ = 4 * ∑ g : B → Bool, (cut g).card := by
      rw [← mul_sum,sum_comm]
      simp only [cut,card_filter]
    _ ≤ 4 * ∑ _ : B → Bool, (cut f).card :=
      Nat.mul_le_mul_left _ (sum_le_sum best)
    _ = _ := by simp [m,mul_comm,mul_left_comm]
  have count := Nat.le_of_mul_le_mul_right bound pos
  have total : same.card + rest.card = s.card :=
    card_filter_add_card_filter_not (s := s) (fun i => a i = b i)
  refine ⟨cut f,(filter_subset ..).trans (filter_subset ..),by omega,.inr ?_⟩
  intro i hi j hj eq
  have h := (mem_filter.mp hi).2.1
  rw [eq,(mem_filter.mp hj).2.2] at h
  contradiction

variable {I V : Type*} [LinearOrder I] [Fintype I] [LinearOrder V]

theorem exists_bounded_score_bins {s t : Finset I} (sub : t ⊆ s) {D : ℕ} (pos : 0 < D)
    (score : I → Fin (s.card / D + 1)) :
    ∃ tag : I → ℕ, (∀ i, tag i < 2 * (s.card / D) + 1) ∧
      (∀ k, (t.filter fun i => tag i = k).card ≤ D) ∧
      (∀ i j, tag i = tag j → score i = score j) := by
  let B := Fin (s.card / D + 1)
  let bins (b : B) := t.filter fun i => score i = b
  let rank (i : I) := (predecessors (bins (score i)) i).card / D
  let idx (i : I) : BlockIndex bins D := ⟨score i,rank i,by
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (card_filter_le _ _))⟩
  let tag (i : I) := (Fintype.equivFin _ (idx i)).val
  have identify {i j} (eq : tag i = tag j) : idx i = idx j :=
    (Fintype.equivFin _).injective (Fin.ext eq)
  have same (i j) (eq : tag i = tag j) : score i = score j :=
    congrArg (fun k : BlockIndex bins D => k.fst) (identify eq)
  refine ⟨tag,?_,?_,same⟩
  · have sum : ∑ b : B, (bins b).card = t.card :=
      (card_eq_sum_card_fiberwise (f := score) (t := univ) (fun _ _ => mem_univ _)).symm
    have div : (∑ b : B, (bins b).card / D) ≤ s.card / D := by
      apply (Nat.le_div_iff_mul_le pos).mpr
      rw [sum_mul]
      exact (sum_le_sum (fun b _ => Nat.div_mul_le_self (bins b).card D)).trans
        (sum.trans_le (card_le_card sub))
    intro i
    apply lt_of_lt_of_le (Fintype.equivFin _ (idx i)).isLt
    rw [Fintype.card_lex,Fintype.card_sigma]
    have count (b : B) : Fintype.card (Fin (blockCount (bins b) D)) = (bins b).card / D + 1 := Fintype.card_fin _
    simp only [count,sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one]
    rw [show Fintype.card B = s.card / D + 1 from Fintype.card_fin _]
    omega
  · intro k
    by_cases found : ∃ i, tag i = k
    · obtain ⟨i,rfl⟩ := found
      refine (card_le_card ?_).trans (orderBlock_card (bins (score i)) pos (rank i))
      intro j hj
      obtain ⟨jt,eq⟩ := mem_filter.mp hj
      have key := same j i eq
      have r : rank j = rank i :=
        congrArg (fun z : BlockIndex bins D => z.snd.val) (identify eq)
      unfold rank at r
      rw [key] at r
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨jt,key⟩,r⟩
    · push Not at found
      simp [found]

/-- Select and pack occurrences of one vertex. When the second triangle
arc and the cycle start share a copy, the river, if retained, must use that copy. -/
theorem exists_terminal_score_partition {rows : I → List V}
    (free : HalfBridgeFree (Before rows) 5)
    (unique : ∀ {i j x y}, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y)
    (v : V) {D : ℕ} (pos : 0 < D) :
    let s := occurrences (fun i => (rows i).toFinset) v
    ∃ t ⊆ s, s.card ≤ 5 * t.card ∧ ∃ tag : I → ℕ,
      (∀ i, tag i < 2 * (s.card / D) + 1) ∧
      (∀ k, (t.filter fun i => tag i = k).card ≤ D) ∧
      (∀ pat : HalfSixTerminalPattern rows v, pat.triangle.river ∈ t →
        pat.triangle.arc 1 ∈ t → pat.cycle 0 ∈ t →
        tag (pat.triangle.arc 1) = tag (pat.cycle 0) →
        tag pat.triangle.river = tag (pat.triangle.arc 1)) := by
  let s := occurrences (fun i => (rows i).toFinset) v
  let B := Fin (s.card / D + 1)
  let arrival (i : I) : B := ⟨(predecessors s i).card / D,
    Nat.lt_succ_of_le (Nat.div_le_div_right (card_filter_le _ _))⟩
  have mono : Monotone arrival := fun _ _ le =>
    Fin.le_iff_val_le_val.mpr (Nat.div_le_div_right (predecessor_count_mono s le))
  let rivers (i : I) := univ.filter fun j =>
    ∃ pat : HalfSixTerminalPattern rows v, pat.triangle.arc 1 = i ∧ pat.triangle.river = j
  let score (i : I) : B := (rivers i).sup arrival
  have window (pat : HalfSixTerminalPattern rows v) :
      score (pat.cycle 0) ≤ arrival pat.triangle.river ∧
      arrival pat.triangle.river ≤ score (pat.triangle.arc 1) := by
    constructor
    · apply Finset.sup_le
      intro j hj
      obtain ⟨other,shared,rfl⟩ := (mem_filter.mp hj).2
      exact mono ((pat.river_le_cycleEnd_of_shared_lateRow free (fun {_ _ _ _} => unique)
        other shared).trans pat.earlier.le)
    · exact le_sup (f := arrival) (mem_filter.mpr ⟨mem_univ _,pat,rfl,rfl⟩)
  obtain ⟨t,sub,large,choice⟩ := exists_fifth_equal_or_cut s arrival score
  refine ⟨t,sub,large,?_⟩
  rcases choice with near | far
  · refine ⟨fun i => (arrival i).val,fun i => by change (arrival i).val < 2 * (s.card / D) + 1; have h := (arrival i).isLt; omega,?_,?_⟩
    · intro k
      exact (card_le_card (show (t.filter fun i => (arrival i).val = k) ⊆ orderBlock s D k from
        fun i hi => mem_filter.mpr ⟨sub (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩)).trans
        (orderBlock_card s pos k)
    · intro pat _ late start eq
      have same : score (pat.triangle.arc 1) = score (pat.cycle 0) := by
        rw [← near _ late,← near _ start]
        exact Fin.ext eq
      obtain ⟨lo,hi⟩ := window pat
      rw [← same] at lo
      exact congrArg Fin.val ((le_antisymm hi lo).trans (near _ late).symm)
  · obtain ⟨tag,bound,fit,same⟩ := exists_bounded_score_bins sub pos score
    refine ⟨tag,bound,fit,?_⟩
    intro pat river late _ eq
    obtain ⟨lo,hi⟩ := window pat
    rw [← same _ _ eq] at lo
    exact (far _ river _ late (le_antisymm hi lo)).elim

open scoped Sigma.Lex

/-- For a linear incidence system, split vertices at any positive
degree width, retaining at least a fifth of all incidences. The number
of labels is at most the original count plus twice the mass over width.
No row is split or reordered. -/
theorem exists_half_six_degree_split_of_unique [Fintype V] (rows : I → List V)
    (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6)
    (unique : ∀ {i j x y}, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y)
    {D : ℕ} (pos : 0 < D) :
    ∃ (size : V → ℕ) (copies : I → List (Σₗ v : V, Fin (size v))),
      (∀ i, ((copies i).map (fun z => z.fst)).Sublist (rows i)) ∧
      (∀ i, (copies i).Nodup) ∧ HalfBridgeFree (Before copies) 6 ∧
      (∀ ⦃i j x y⦄, i ≠ j → x ∈ copies i → x ∈ copies j → y ∈ copies i → y ∈ copies j → x = y) ∧
      (∀ z, (occurrences (fun i => (copies i).toFinset) z).card ≤ D) ∧
      (∑ i, (rows i).length) ≤ 5 * (∑ i, (copies i).length) ∧
      (∑ v, size v) ≤ Fintype.card V + 2 * ((∑ i, (rows i).length) / D) := by
  have five : HalfBridgeFree (Before rows) 5 := fun _ h => free (h.trans (by decide))
  let s (v : V) := occurrences (fun i => (rows i).toFinset) v
  choose t sub retain tag bound fit safe using
    fun v => exists_terminal_score_partition five (fun {_ _ _ _} => unique) v pos
  let size (v : V) := 2 * ((s v).card / D) + 1
  let W := Σₗ v : V, Fin (size v)
  let project (z : W) := z.fst
  let label (i : I) (v : V) : W := ⟨v,tag v i,bound v i⟩
  let kept (i : I) := (rows i).filter fun v => decide (i ∈ t v)
  let copies (i : I) := (kept i).map (label i)
  have keptSub (i) : (kept i).Sublist (rows i) := List.filter_sublist
  have proj (i) : (copies i).map project = kept i := by
    unfold copies
    rw [List.map_map]
    exact List.map_id _
  have projected (i) : ((copies i).map project).Sublist (rows i) := (proj i).symm ▸ keptSub i
  have nodup (i) : (copies i).Nodup := ((projected i).nodup (simple i)).of_map _
  have location {i} {z : W} (on : z ∈ copies i) :
      project z ∈ rows i ∧ i ∈ t (project z) ∧ z = label i (project z) := by
    obtain ⟨v,h,rfl⟩ := List.mem_map.mp on
    exact ⟨(keptSub i).subset h,of_decide_eq_true (List.mem_filter.mp h).2,rfl⟩
  have same {i x y} (hx : x ∈ copies i) (hy : y ∈ copies i)
      (eq : project x = project y) : x = y :=
    (location hx).2.2.trans ((congrArg (label i) eq).trans (location hy).2.2.symm)
  have steps {i x y} (h : Before copies i x y) : Before rows i (project x) (project y) :=
    listBefore_of_sublist (simple i) (projected i) (listBefore_map project
      ((projected i).nodup (simple i)) h)
  have noReturn {i j x y z} (xy : Before copies i x y) (yz : Before copies j y z)
      (eq : project x = project z) : x = z := by
    by_cases ij : i = j
    · subst j
      exact same xy.1 yz.2.1 eq
    exact (listBefore_ne (steps xy) (unique ij (steps xy).1
      (eq.symm ▸ (steps yz).2.1) (steps xy).2.1 (steps yz).1)).elim
  have mass : (∑ v, (s v).card) = ∑ i, (rows i).length := by
    unfold s
    rw [sum_occurrences]
    exact sum_congr rfl fun i _ => List.toFinset_card_of_nodup (simple i)
  refine ⟨size,copies,projected,nodup,?_,?_,?_,?_,?_⟩
  · intro k h b early
    by_cases short : k ≤ 3
    · exact five.split_list_vertices_five_of_no_split_return project
        (fun {_ _ _} => steps) (fun {_ _ _ _ _} => noReturn) (by omega) b early
    have hk : k = 4 := by omega
    subst k
    have collision := (free.project_half_six_terminal_collision project (fun {_ _ _} => steps)
      (fun {_ _ _ _ _} => noReturn) b early).1
    let pat := HalfSixTerminalPattern.ofBridge b project (fun {_ _ _} => steps) collision early
    let v := project (b.vertex 5)
    have river := location b.riverStep.2.1
    have late := location (b.arcStep (1 : Fin 5)).2.1
    have start := location (b.arcStep (2 : Fin 5)).1
    change _ ∧ b.arc 1 ∈ t (project (b.vertex 2)) ∧ b.vertex 2 = label (b.arc 1) (project (b.vertex 2)) at late
    change _ ∧ b.arc 2 ∈ t (project (b.vertex 2)) ∧ b.vertex 2 = label (b.arc 2) (project (b.vertex 2)) at start
    rw [collision] at late start
    have eq : tag v (b.arc 1) = tag v (b.arc 2) :=
      congrArg (fun z : W => z.snd.val) (late.2.2.symm.trans start.2.2)
    have forced : tag v b.river = tag v (b.arc 1) :=
      safe v pat river.2.1 late.2.1 start.2.1 eq
    have joined : label b.river v = label (b.arc 1) v :=
      congrArg (fun r : Fin (size v) => (⟨v,r⟩ : W)) (Fin.ext forced)
    exact (by decide : (5 : Fin 6) ≠ 2)
      (b.distinctVertices (river.2.2.trans (joined.trans late.2.2.symm)))
  · intro i j x y ij xi xj yi yj
    exact same xi yi (unique ij (location xi).1 (location xj).1 (location yi).1 (location yj).1)
  · intro z
    refine (card_le_card ?_).trans (fit (project z) z.snd.val)
    intro i hi
    have loc := location (List.mem_toFinset.mp ((mem_occurrences (marks := fun i => (copies i).toFinset)).mp hi))
    exact mem_filter.mpr ⟨loc.2.1,congrArg (fun w : W => w.snd.val) loc.2.2.symm⟩
  · have actual (v : V) : occurrences (fun i => (kept i).toFinset) v = t v := by
      ext i
      rw [mem_occurrences,List.mem_toFinset]
      simp only [kept,List.mem_filter,decide_eq_true_eq]
      exact ⟨And.right,fun hi => ⟨List.mem_toFinset.mp ((mem_occurrences (marks := fun i => (rows i).toFinset)).mp (sub v hi)),hi⟩⟩
    have count : (∑ v, (t v).card) = ∑ i, (copies i).length := by
      simp_rw [← actual]
      rw [sum_occurrences]
      apply sum_congr rfl
      intro i _
      exact (List.toFinset_card_of_nodup ((keptSub i).nodup (simple i))).trans
        (List.length_map (f := label i)).symm
    rw [← mass,← count,mul_sum]
    exact sum_le_sum fun v _ => retain v
  · have div : (∑ v, (s v).card / D) ≤ (∑ i, (rows i).length) / D := by
      apply (Nat.le_div_iff_mul_le pos).mpr
      rw [sum_mul]
      exact (sum_le_sum (fun v _ => Nat.div_mul_le_self (s v).card D)).trans_eq mass
    simp only [size,sum_add_distrib,← mul_sum,sum_const,card_univ,smul_eq_mul,mul_one]
    omega

/-- The degree split applies to arbitrary simple half-six-free input.
First prune opposite intersections. Each nonempty row contributes an
additional unit to the pre-split retention bound. -/
theorem exists_half_six_degree_split [Fintype V] {p : ℕ} (rows : Fin p → List V)
    (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6)
    {D : ℕ} (pos : 0 < D) :
    ∃ (size : V → ℕ) (copies : Fin p → List (Σₗ v : V, Fin (size v))),
      (∀ i, ((copies i).map (fun z => z.fst)).Sublist (rows i)) ∧
      (∀ i, (copies i).Nodup) ∧ HalfBridgeFree (Before copies) 6 ∧
      (∀ ⦃i j x y⦄, i ≠ j → x ∈ copies i → x ∈ copies j → y ∈ copies i → y ∈ copies j → x = y) ∧
      (∀ z, (occurrences (fun i => (copies i).toFinset) z).card ≤ D) ∧
      (∑ i, (rows i).length) + (univ.filter fun i => rows i ≠ []).card ≤ 10 * (∑ i, (copies i).length) ∧
      (∑ v, size v) ≤ Fintype.card V + 2 * ((∑ i, (rows i).length) / D) := by
  have sub := removeOppositeIntersections_sublist rows
  obtain ⟨size,copies,project,simple',free',unique,fit,mass,bound⟩ :=
    exists_half_six_degree_split_of_unique (removeOppositeIntersections rows)
      (fun i => (sub i).nodup (simple i)) (removeOppositeIntersections_halfFree simple free)
      (fun {_ _ _ _} h => removeOppositeIntersections_unique simple free (by decide) h) pos
  have retained := removeOppositeIntersections_mass_with_nonempty_paths simple free (by decide)
  have small : (∑ i, (removeOppositeIntersections rows i).length) ≤ ∑ i, (rows i).length :=
    sum_le_sum fun i _ => (sub i).length_le
  exact ⟨size,copies,fun i => (project i).trans (sub i),simple',free',unique,fit,by omega,
    bound.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.div_le_div_right small)) _)⟩

end OnlineReachabilityPreservers
