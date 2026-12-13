import OnlineReachabilityPreservers.WindowPairCollision
import OnlineReachabilityPreservers.WindowPairScore

/-! Realize both threshold partitions by copying vertices. A vertex omitted
by the selection needs no slot, even if it occurred before partitioning. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.WindowPair
open Detour Finset TerminalCut
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn

variable {p n t : ℕ} {outer rows : Fin p → List (Fin n)}

theorem pack_at {K g r : ℕ} (range : K ≤ 2*g+6) (window : K ≤ g+r+4)
    (width : r ≤ 4) (wide : 2 ≤ r) (ss : ∀ i, (outer i).Nodup) (inside : ∀ i, (rows i).Sublist (outer i))
    (free : HalfBridgeFree (Before outer) K)
    (two : Reserved outer rows 2) (longCut : Reserved outer rows r) (safe : NoCycle rows g)
    (hn : 0 < n) (dense : n ≤ ∑ i, (rows i).length) (ht : 0 < t)
    (limit : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card / ((∑ i, (rows i).length)/n) < 2^(t*t)) :
    ∃ D ≥ (∑ i, (rows i).length)/n, ∃ (size : Fin n → ℕ)
      (copies : Fin p → List (Σₗ v : Fin n, Fin (size v))),
      (∀ i, ((copies i).map (fun z => z.fst)).Sublist (rows i)) ∧
      (∀ i, (copies i).Nodup) ∧ HalfBridgeFree (Before copies) K ∧
      (∀ z, (occurrences (fun i => (copies i).toFinset) z).card ≤ D) ∧
      (∑ i, (rows i).length) ≤ 16000*t*(∑ i, (copies i).length) ∧
      (∑ v, size v)*D ≤ 32100*(∑ i, (copies i).length) := by
  have simple (i) := (inside i).nodup (ss i)
  let s (v : Fin n) := occurrences (fun i => (rows i).toFinset) v
  have mass : (∑ v, (s v).card) = ∑ i, (rows i).length := by
    unfold s
    rw [sum_occurrences]
    exact sum_congr rfl fun i _ => List.toFinset_card_of_nodup (simple i)
  let rankAt (t : ℕ) (v : Fin n) := score (s v) outer v t
  have ord (v) : Ordered (s v) (rankAt 2 v) (rankAt r v) := by
    classical
    intro i
    refine ⟨min_le_min le_rfl ?_,min_le_left ..⟩
    apply Finset.sup_le
    intro R h
    obtain ⟨a,len,rest⟩ := (mem_filter.mp h).2
    exact le_sup (f:=rank (s v)) (mem_filter.mpr ⟨mem_univ _,⟨a,len.trans wide,rest⟩⟩)
  obtain ⟨D,wide,m,c,large,cost,each⟩ :=
    select_local s _ _ ord hn dense mass ht limit
  choose size budget u sub retain tag bound fit short long using each
  let W := Σₗ v : Fin n, Fin (size v)
  let project (z : W) := z.fst
  have pay := sum_le_sum (s:=univ) fun v _ => retain v
  rw [← mul_sum] at pay
  have available : ∃ v, (u v).Nonempty := by
    by_contra! h
    have empty (v) : (u v).card = 0 := card_eq_zero.mpr (h v)
    simp only [empty,sum_const_zero,mul_zero] at pay
    have bad := large.trans (Nat.mul_le_mul_left _ pay)
    rw [mul_zero] at bad
    omega
  obtain ⟨v₀,i₀,h₀⟩ := available
  let fallback : W := ⟨v₀,tag v₀ i₀,bound v₀ i₀ h₀⟩
  let label (i : Fin p) (v : Fin n) : W :=
    if h : i ∈ u v then ⟨v,tag v i,bound v i h⟩ else fallback
  have eq (v i) (h : i ∈ u v) :
      label i v = (⟨v,tag v i,bound v i h⟩ : W) := dite_eq_left h
  let kept (i : Fin p) := (rows i).filter fun v => decide (i ∈ u v)
  let copies (i : Fin p) := (kept i).map (label i)
  have keptSub (i) : (kept i).Sublist (rows i) := List.filter_sublist
  have selected {i v} (h : v ∈ kept i) : i ∈ u v :=
    of_decide_eq_true (List.mem_filter.mp h).2
  have proj (i) : (copies i).map project = kept i := by
    unfold copies
    rw [List.map_map]
    refine Eq.trans ?_ (List.map_id (kept i))
    apply List.map_congr_left
    intro v h
    rw [Function.comp_apply,eq v i (selected h)]
    rfl
  have projected (i) : ((copies i).map project).Sublist (rows i) := (proj i).symm ▸ keptSub i
  have nodup (i) : (copies i).Nodup := ((projected i).nodup (simple i)).of_map _
  have location {i} {z : W} (on : z ∈ copies i) :
      i ∈ u (project z) ∧ z.snd.val = tag (project z) i := by
    obtain ⟨v,h,rfl⟩ := List.mem_map.mp on
    rw [eq v i (selected h)]
    exact ⟨selected h,rfl⟩
  have steps {i x y} (h : Before copies i x y) : Before rows i (project x) (project y) :=
    listBefore_of_sublist (simple i) (projected i) (listBefore_map project
      ((projected i).nodup (simple i)) h)
  have actual (v) : occurrences (fun i => (kept i).toFinset) v = u v := by
    ext i
    rw [mem_occurrences,List.mem_toFinset]
    simp only [kept,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun hi => ⟨List.mem_toFinset.mp
      ((mem_occurrences (marks := fun i => (rows i).toFinset)).mp (sub v hi)),hi⟩⟩
  have count : (∑ v, (u v).card) = ∑ i, (copies i).length := by
    simp_rw [← actual]
    rw [sum_occurrences]
    apply sum_congr rfl
    intro i _
    exact (List.toFinset_card_of_nodup ((keptSub i).nodup (simple i))).trans
      (List.length_map (f := label i)).symm
  rw [count] at pay
  refine ⟨D,wide,size,copies,projected,nodup,?_,?_,?_,?_⟩
  · refine copies_free_at range window width ss inside free two longCut safe project (fun {_ _ _} => steps) ?_
    intro R i z x y river late start same le k either enter top
    obtain ⟨hr,rx⟩ := location river
    obtain ⟨hi,iy⟩ := location late
    obtain ⟨hz,zy⟩ := location start
    rw [same] at hi iy hz zy
    have sep : Separate (s (project x)) (u (project x)) (tag (project x))
        (score (s (project x)) outer (project x) k) := by
      rcases either with rfl|rfl
      · exact short _
      exact long _
    have link := sep hi hz hr (iy.symm.trans zy) (departure _ top) (arrival _ le enter)
    have sameVal := rx.trans (link.trans iy.symm)
    obtain ⟨v,j⟩ := x
    obtain ⟨w,l⟩ := y
    change w = v at same
    subst w
    exact congrArg (fun r : Fin (size v) => (⟨v,r⟩ : W)) (Fin.ext sameVal)
  · intro z
    refine (card_le_card ?_).trans (fit (project z) z.snd.val)
    intro i hi
    have loc := location (List.mem_toFinset.mp ((mem_occurrences (marks := fun i => (copies i).toFinset)).mp hi))
    exact mem_filter.mpr ⟨loc.1,loc.2.symm⟩
  · exact large.trans ((Nat.mul_le_mul_left _ pay).trans_eq (by ring))
  · have h := sum_le_sum (s:=univ) fun v _ => budget v
    rw [← sum_mul,sum_add_distrib,← mul_sum] at h
    omega

theorem pack (ss : ∀ i, (outer i).Nodup) (inside : ∀ i, (rows i).Sublist (outer i))
    (free : HalfBridgeFree (Before outer) 9)
    (two : Reserved outer rows 2) (three : Reserved outer rows 3) (safe : NoCycle rows 2)
    (hn : 0 < n) (dense : n ≤ ∑ i, (rows i).length) (ht : 0 < t)
    (limit : p / ((∑ i, (rows i).length)/n) < 2^(t*t)) :
    ∃ D ≥ (∑ i, (rows i).length)/n, ∃ (size : Fin n → ℕ)
      (copies : Fin p → List (Σₗ v : Fin n, Fin (size v))),
      (∀ i, ((copies i).map (fun z => z.fst)).Sublist (rows i)) ∧
      (∀ i, (copies i).Nodup) ∧ HalfBridgeFree (Before copies) 9 ∧
      (∀ z, (occurrences (fun i => (copies i).toFinset) z).card ≤ D) ∧
      (∑ i, (rows i).length) ≤ 16000*t*(∑ i, (copies i).length) ∧
      (∑ v, size v)*D ≤ 32100*(∑ i, (copies i).length) := by
  refine pack_at (by decide) (by decide) (by decide) (by decide)
    ss inside free two three safe hn dense ht (fun v => ?_)
  have upper : (occurrences (fun i => (rows i).toFinset) v).card ≤ p := by
    simpa only [Fintype.card_fin] using card_le_univ (occurrences (fun i => (rows i).toFinset) v)
  exact (Nat.div_le_div_right upper).trans_lt limit

end OnlineReachabilityPreservers.WindowPair
