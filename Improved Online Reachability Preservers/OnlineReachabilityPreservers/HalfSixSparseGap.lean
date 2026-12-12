import OnlineReachabilityPreservers.HalfSixSparseBins

/-! Fine-scale row packing charged to one selected gap class. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
variable {n p L g : ℕ} {rows : Fin p → List (Fin n)} {i : Fin p}

/-- The number of pieces now depends on the selected mass and on the
number of coarse blocks, even if the row has many fine blocks. -/
def SparseGapPack (rows : Fin p → List (Fin n)) (i : Fin p) (L g m : ℕ) : Prop :=
  ∃ q ≤ (rows i).length/L/g + 2*(m/L) + 1, ∃ pieces : Fin q → List (Fin n),
    (∀ j, (pieces j).Sublist (rows i)) ∧
    (∀ ⦃a b x⦄, a ≠ b → x ∈ pieces a → x ∈ pieces b → False) ∧
    (∀ j, (pieces j).length ≤ L) ∧
    m ≤ 50 * ∑ j, (pieces j).length ∧
    RowScoreSeparated rows pieces (fun _ => i) RowArcStart ∧
    RowScoreSeparated rows pieces (fun _ => i) RowEarlyStart

private theorem sparse_offset (simple : (rows i).Nodup) (pos : 0 < L)
    (s : Finset (Fin n)) (sub : s ⊆ (rows i).toFinset) {m k : ℕ}
    (lower : m ≤ 2*s.card) (upper : s.card ≤ m)
    (away : ∀ x ∈ s, (rows i).idxOf x/L/g ≠ rowStartRank rows i (RowArcStart rows i x)/L/g)
    (diff : ∀ x ∈ s, rowStartRank rows i (RowEarlyStart rows i x)/L/g =
      rowStartRank rows i (RowArcStart rows i x)/L/g + k) : SparseGapPack rows i L g m := by
  let path := rows i
  let A (x : Fin n) := rowStartRank rows i (RowArcStart rows i x)
  let B (x : Fin n) := rowStartRank rows i (RowEarlyStart rows i x)
  have limit (f : Fin n → Prop) : rowStartRank rows i f ≤ path.length := by
    classical
    exact Finset.sup_le fun _ _ => List.idxOf_le_length
  let D := path.length/L/g
  let src (x : Fin n) : Fin (D+1) := ⟨path.idxOf x/L/g,Nat.lt_succ_of_le
    (Nat.div_le_div_right (Nat.div_le_div_right List.idxOf_le_length))⟩
  let dst (x : Fin n) : Fin (D+1) := ⟨A x/L/g,Nat.lt_succ_of_le
    (Nat.div_le_div_right (Nat.div_le_div_right (limit _)))⟩
  obtain ⟨u,us,keep,choice⟩ := exists_fifth_equal_or_cut s src dst
  have avoid (x) (hx : x ∈ u) (y) (hy : y ∈ u) : path.idxOf x/L/g ≠ A y/L/g := by
    rcases choice with near | far
    · exact (away x (us hx) (congrArg Fin.val (near x hx))).elim
    exact fun e => far x hx y hy (Fin.ext e)
  obtain ⟨f,mono,fit,refineGrid,load⟩ := halfSix_compressed_grid path u (us.trans sub) pos g
  let K := D + u.card/L
  let a (x : Fin n) : Fin (K+1) := ⟨f (path.idxOf x),Nat.lt_succ_of_le
    (fit _ List.idxOf_le_length)⟩
  let b (x : Fin n) : Fin (K+1) := ⟨f (B x),Nat.lt_succ_of_le (fit _ (limit _))⟩
  have capacity (j) : (u.filter fun x => a x = j).card ≤ L := by
    refine (card_le_card ?_).trans (load j.val)
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,congrArg Fin.val (mem_filter.mp hx).2⟩
  obtain ⟨t,tu,credit,tag,width,same,forced⟩ := halfSix_sparse_tags u pos a b capacity
  let J := Fin (K + u.card/L + 1)
  let pieces (j : J) := path.filter fun x => decide (x ∈ t ∧ tag x = j)
  have below (j : J) : (pieces j).Sublist path := List.filter_sublist
  have mem {x j} : x ∈ pieces j ↔ x ∈ t ∧ tag x = j := by
    simp only [pieces,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨List.mem_toFinset.mp (sub (us (tu h.1))),h⟩⟩
  have len (j : J) : (pieces j).length = (t.filter fun x => tag x = j).card := by
    have eq : (pieces j).toFinset = t.filter fun x => tag x = j := by
      ext x
      rw [List.mem_toFinset,mem,mem_filter]
    rw [← eq,List.toFinset_card_of_nodup ((below j).nodup simple)]
  have share {j : J} {z w x y : Fin n} (zw : SourceAudit.BeforeIn pieces j z w)
      (hx : x ∈ [z,w]) (hy : y ∈ [z,w]) :
      x ∈ t ∧ y ∈ t ∧ tag x = j ∧ b x = b y := by
    have on {v} (hv : v ∈ [z,w]) : v ∈ t ∧ tag v = j := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl
      · exact mem.mp zw.1
      · exact mem.mp zw.2.1
    exact ⟨(on hx).1,(on hy).1,(on hx).2,same x (on hx).1 y (on hy).1
      ((on hx).2.trans (on hy).2.symm)⟩
  refine ⟨K+u.card/L+1,?_,pieces,below,?_,fun j => (len j).trans_le (width j),?_,?_,?_⟩
  · have h := Nat.div_le_div_right (c := L) ((card_le_card us).trans upper)
    unfold K D path
    omega
  · intro x y z h hx hy
    exact h ((mem.mp hx).2.symm.trans (mem.mp hy).2)
  · have total : (∑ j, (pieces j).length) = t.card := by
      simp_rw [len]
      exact (card_eq_sum_card_fiberwise (f := tag) (t := univ) (fun _ _ => mem_univ _)).symm
    rw [total]
    omega
  · intro j l x y z w _ _ xy zw c hc d hd lo hi
    obtain ⟨ct,dt,_,eq⟩ := share zw hc hd
    have coarse := refineGrid (B c) (B d) (congrArg Fin.val eq)
    have first : B c/L/g = A c/L/g + k := diff c (us (tu ct))
    have last : B d/L/g = A d/L/g + k := diff d (us (tu dt))
    have before := (listBefore_of_sublist (paths := fun _ : J => path) simple (below j) xy).2.2
    have low : A c/L/g ≤ path.idxOf x/L/g := Nat.div_le_div_right (Nat.div_le_div_right lo)
    have high : path.idxOf x/L/g ≤ A d/L/g :=
      Nat.div_le_div_right (Nat.div_le_div_right (before.le.trans hi))
    exact avoid x (tu (mem.mp xy.1).1) c (tu ct) (by omega)
  · intro j l x y z w apart _ xy zw c hc d hd lo hi
    obtain ⟨ct,_,cj,eq⟩ := share zw hc hd
    have before := (listBefore_of_sublist (paths := fun _ : J => path) simple (below j) xy).2.2
    have e : f (B c) = f (B d) := congrArg Fin.val eq
    have hit : a x = b c := Fin.ext (le_antisymm ((mono (before.le.trans hi)).trans_eq e.symm) (mono lo))
    obtain ⟨xt,xj⟩ := mem.mp xy.1
    exact apart (xj.symm.trans ((forced x xt c ct hit).trans cj))

private theorem gap_quotient {a b w : ℕ} (pos : 0 < w) (low : a + w ≤ b)
    (high : b < a + 2*w) : b/w = a/w + 1 ∨ b/w = a/w + 2 := by
  have l : a/w + 1 ≤ b/w := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    rw [add_mul,one_mul]
    exact (Nat.add_le_add_right (Nat.div_mul_le_self a w) w).trans low
  have h : b/w < a/w + 3 := by
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    have x := Nat.mod_add_div a w
    have y := Nat.mod_lt a pos
    rw [add_mul,mul_comm (a/w) w]
    omega
  omega

/-- The extra slots for a gap of g fine blocks cost one per coarse
block, plus twice the selected mass divided by the width. -/
theorem halfSix_sparse_gap (simple : (rows i).Nodup) (pos : 0 < L) (pg : 0 < g)
    (s : Finset (Fin n)) (inc : s ⊆ rowScoreGapBand rows i L g) :
    SparseGapPack rows i L g s.card := by
  let A (x : Fin n) := rowStartRank rows i (RowArcStart rows i x)
  let B (x : Fin n) := rowStartRank rows i (RowEarlyStart rows i x)
  let part (k : ℕ) := s.filter fun x => B x/L/g = A x/L/g + k
  have off (x) (hx : x ∈ s) : B x/L/g = A x/L/g + 1 ∨ B x/L/g = A x/L/g + 2 := by
    have h := (mem_filter.mp (inc hx)).2
    exact gap_quotient pg h.1 h.2
  have cover : s ⊆ part 1 ∪ part 2 := by
    intro x hx
    rcases off x hx with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hx,h⟩)
  have total := (card_le_card cover).trans (card_union_le _ _)
  have pick : ∃ k, s.card ≤ 2*(part k).card := by
    by_cases h : s.card ≤ 2*(part 1).card
    · exact ⟨1,h⟩
    exact ⟨2,by omega⟩
  obtain ⟨k,keep⟩ := pick
  have sub : part k ⊆ s := filter_subset ..
  have on := sub.trans (inc.trans (filter_subset ..))
  refine sparse_offset (k := k) simple pos _ on keep (card_le_card sub) ?_
    (fun _ hx => (mem_filter.mp hx).2)
  intro x hx
  have low : B x ≤ (rows i).idxOf x := by
    apply rowStartRank_le _ (List.mem_toFinset.mp (on hx))
    intro y hy xy
    exact xy.2.2.asymm hy.1.2.2
  have order : B x/L/g ≤ (rows i).idxOf x/L/g :=
    Nat.div_le_div_right (Nat.div_le_div_right low)
  have jump := off x (sub hx)
  change (rows i).idxOf x/L/g ≠ A x/L/g
  omega

end OnlineReachabilityPreservers
