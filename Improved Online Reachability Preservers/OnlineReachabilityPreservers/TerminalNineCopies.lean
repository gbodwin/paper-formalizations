import OnlineReachabilityPreservers.TerminalNineCollision

/-! Use insertion ranks for the downward closures of the entrances.
A test fixed on the whole subfamily determines the window at every vertex. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.TerminalNine
open Detour Finset HalfCrossing TerminalCut
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn
variable {p D : ℕ} {V : Type} [LinearOrder V] [Fintype V]

theorem pack {outer rows : Fin p → List V}
    (ss : ∀ i, (outer i).Nodup) (inside : ∀ i, (rows i).Sublist (outer i))
    (free : HalfBridgeFree (Before outer) 9) {test : Test}
    (bad : Missing outer rows test) (cut : Reserved outer rows (window test))
    (safe : NoCycle rows 2)
    (unique : Unique rows) (pos : 0 < D) :
    ∃ (size : V → ℕ) (copies : Fin p → List (Σₗ v : V, Fin (size v))),
      (∀ i, ((copies i).map (fun z => z.fst)).Sublist (rows i)) ∧
      (∀ i, (copies i).Nodup) ∧ HalfBridgeFree (Before copies) 9 ∧
      (∀ ⦃i j x y⦄, i ≠ j → x ∈ copies i → x ∈ copies j → y ∈ copies i → y ∈ copies j → x = y) ∧
      (∀ z, (occurrences (fun i => (copies i).toFinset) z).card ≤ D) ∧
      (∑ i, (rows i).length) ≤ 5 * (∑ i, (copies i).length) ∧
      (∑ v, size v) ≤ Fintype.card V + 2 * ((∑ i, (rows i).length) / D) := by
  have simple (i) := (inside i).nodup (ss i)
  let s (v : V) := occurrences (fun i => (rows i).toFinset) v
  choose u sub retain tag bound fit separate using
    fun v => partition (Reach outer (window test) v) (s v) pos
  let size (v : V) := 2 * ((s v).card / D) + 1
  let W := Σₗ v : V, Fin (size v)
  let project (z : W) := z.fst
  let label (i : Fin p) (v : V) : W := ⟨v,tag v i,bound v i⟩
  let kept (i : Fin p) := (rows i).filter fun v => decide (i ∈ u v)
  let copies (i : Fin p) := (kept i).map (label i)
  have keptSub (i) : (kept i).Sublist (rows i) := List.filter_sublist
  have proj (i) : (copies i).map project = kept i := by
    unfold copies
    rw [List.map_map]
    exact List.map_id _
  have projected (i) : ((copies i).map project).Sublist (rows i) := (proj i).symm ▸ keptSub i
  have nodup (i) : (copies i).Nodup := ((projected i).nodup (simple i)).of_map _
  have location {i} {z : W} (on : z ∈ copies i) :
      project z ∈ rows i ∧ i ∈ u (project z) ∧ z = label i (project z) := by
    obtain ⟨v,h,rfl⟩ := List.mem_map.mp on
    exact ⟨(keptSub i).subset h,of_decide_eq_true (List.mem_filter.mp h).2,rfl⟩
  have same {i x y} (hx : x ∈ copies i) (hy : y ∈ copies i)
      (eq : project x = project y) : x = y :=
    (location hx).2.2.trans ((congrArg (label i) eq).trans (location hy).2.2.symm)
  have steps {i x y} (h : Before copies i x y) : Before rows i (project x) (project y) :=
    listBefore_of_sublist (simple i) (projected i) (listBefore_map project
      ((projected i).nodup (simple i)) h)
  have mass : (∑ v, (s v).card) = ∑ i, (rows i).length := by
    unfold s
    rw [sum_occurrences]
    exact sum_congr rfl fun i _ => List.toFinset_card_of_nodup (simple i)
  refine ⟨size,copies,projected,nodup,?_,?_,?_,?_,?_⟩
  · refine TerminalNine.copies_free ss inside free bad cut safe project
      (fun {_ _ _} => steps) ?_
    intro R i z x y river late start eq entrance top
    obtain ⟨_,hr,rx⟩ := location river
    obtain ⟨_,hi,iy⟩ := location late
    obtain ⟨_,hz,zy⟩ := location start
    rw [eq] at hi iy hz zy
    have sameTag : tag (project x) i = tag (project x) z :=
      congrArg (fun a : W => a.snd.val) (iy.symm.trans zy)
    have force := separate (project x) hr hi hz entrance top sameTag
    have join : label R (project x) = label i (project x) :=
      congrArg (fun a : Fin (size (project x)) => (⟨project x,a⟩ : W)) (Fin.ext force)
    exact rx.trans (join.trans iy.symm)
  · intro i j x y ij xi xj yi yj
    have lift {j x} (mem : x ∈ copies j) := (location mem).1
    exact same xi yi (unique ij (lift xi) (lift xj) (lift yi) (lift yj))
  · intro z
    refine (card_le_card ?_).trans (fit (project z) z.snd.val)
    intro i hi
    have loc := location (List.mem_toFinset.mp ((mem_occurrences (marks := fun i => (copies i).toFinset)).mp hi))
    exact mem_filter.mpr ⟨loc.2.1,congrArg (fun w : W => w.snd.val) loc.2.2.symm⟩
  · have actual (v : V) : occurrences (fun i => (kept i).toFinset) v = u v := by
      ext i
      rw [mem_occurrences,List.mem_toFinset]
      simp only [kept,List.mem_filter,decide_eq_true_eq]
      exact ⟨And.right,fun hi => ⟨List.mem_toFinset.mp ((mem_occurrences (marks := fun i => (rows i).toFinset)).mp (sub v hi)),hi⟩⟩
    have count : (∑ v, (u v).card) = ∑ i, (copies i).length := by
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

end OnlineReachabilityPreservers.TerminalNine
