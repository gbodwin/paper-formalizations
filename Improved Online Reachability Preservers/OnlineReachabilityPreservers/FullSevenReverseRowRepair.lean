import OnlineReachabilityPreservers.FullSevenMirrorMiddle
import OnlineReachabilityPreservers.FullSevenOppositePieceMatching

/-! Erase the smaller of two rank classes on one orientation of each reverse pair. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn

/-- For complementary ranks, the sum of the block indices takes at most
two values, independently of the number of blocks. -/
theorem complementary_block_sum_bounds {width length rank : ℕ} (widthPos : 0 < width)
    (belongs : rank < length) :
    rank/width + (length-1-rank)/width ≤ (length-1)/width ∧
      (length-1)/width ≤ rank/width + (length-1-rank)/width + 1 := by
  let complement := length-1-rank
  let i := rank/width
  let j := complement/width
  have total : rank + complement = length-1 := by dsimp [complement]; omega
  have bounds₁ : i*width ≤ rank := Nat.div_mul_le_self _ _
  have bounds₂ : j*width ≤ complement := Nat.div_mul_le_self _ _
  constructor
  · apply (Nat.le_div_iff_mul_le widthPos).mpr
    rw [Nat.add_mul]
    exact (Nat.add_le_add bounds₁ bounds₂).trans_eq total
  · have end₁ : rank < (i+1)*width := by
      simpa [i,Nat.mul_comm] using Nat.lt_mul_div_succ rank widthPos
    have end₂ : complement < (j+1)*width := by
      simpa [j,Nat.mul_comm] using Nat.lt_mul_div_succ complement widthPos
    change (length-1)/width ≤ i+j+1
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul widthPos).mpr
    have combine := Nat.add_lt_add end₁ end₂
    have arithmetic : (i+j+1+1)*width = (i+1)*width+(j+1)*width := by ring
    have target : rank+complement < (i+j+1+1)*width := combine.trans_eq arithmetic.symm
    exact total ▸ target

/-- More than one block is allowed. Keeping the heavier of the two
classes makes block co-membership agree under rank reversal. -/
theorem exists_heavy_complementary_block_color (width length : ℕ) (widthPos : 0 < width) :
    ∃ keep : Finset (Fin length), length ≤ 2*keep.card ∧
      ∀ x ∈ keep, ∀ y ∈ keep,
        (x.val/width = y.val/width ↔
          (length-1-x.val)/width = (length-1-y.val)/width) := by
  classical
  let color (x : Fin length) := x.val/width + (length-1-x.val)/width
  let top := (length-1)/width
  let A := (Finset.univ : Finset (Fin length)).filter (fun x => color x = top)
  let B := (Finset.univ : Finset (Fin length)) \ A
  have all : A.card + B.card = length := by
    have partition := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
    change B.card + A.card = (Finset.univ : Finset (Fin length)).card at partition
    simpa [add_comm] using partition
  have constant {keep : Finset (Fin length)} {c : ℕ}
      (hits : ∀ x ∈ keep, color x = c) (x : Fin length) (hx : x ∈ keep)
      (y : Fin length) (hy : y ∈ keep) :
      x.val/width = y.val/width ↔ (length-1-x.val)/width = (length-1-y.val)/width := by
    have eq : color x = color y := (hits x hx).trans (hits y hy).symm
    unfold color at eq
    constructor <;> intro h <;> omega
  by_cases useA : B.card ≤ A.card
  · exact ⟨A,by omega,constant (fun _ h => (Finset.mem_filter.mp h).2)⟩
  · refine ⟨B,by omega,constant (c := top-1) ?_⟩
    intro x on
    have nt : color x ≠ top := by
      intro same
      exact (Finset.mem_sdiff.mp on).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,same⟩)
    have bounds : color x ≤ top ∧ top ≤ color x + 1 :=
      complementary_block_sum_bounds widthPos x.isLt
    omega

private theorem sameList_eq_of_full_two {n p : ℕ} {paths : Fin p → List (Fin n)}
    (simple : ∀ i, (paths i).Nodup) (free : BridgeFree (Before paths) 2)
    {i j : Fin p} (long : 2 ≤ (paths i).length) (equal : paths i = paths j) : i = j := by
  by_contra apart
  let x := (paths i)[0]'(by omega)
  let y := (paths i)[1]'(by omega)
  have step : Before paths i x y :=
    ⟨List.getElem_mem _,List.getElem_mem _,by
      rw [show (paths i).idxOf x = 0 from (simple i).idxOf_getElem 0 _,
        show (paths i).idxOf y = 1 from (simple i).idxOf_getElem 1 _]
      decide⟩
  exact no_parallel_list_steps free.halfFree (by decide) apart step
    (show Before paths j x y from by simpa only [SourceAudit.BeforeIn,← equal] using step)

/-- If each opposed comparison belongs to a pair of exact reverse rows,
one-step safety at any positive width costs at most a quarter of the
original incidence mass. Only one orientation of each pair is trimmed. -/
theorem exists_opposite_erasure_of_reverse_rows {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : BridgeFree (Before paths) 2) {width : ℕ} (widthPos : 0 < width)
    (exactReverse : ∀ ⦃i q x y⦄, i ≠ q → Before paths i x y → Before paths q y x →
      paths q = (paths i).reverse) :
    ∃ deleted : Finset (ListBlockIndex paths width × Fin n),
      NoCrossedParentReturnUpTo paths
        (erasePieceIncidences (splitListPaths paths width) deleted) Sigma.fst 1 ∧
      4*deleted.card ≤ ∑ i, (paths i).length := by
  classical
  let L (i : Fin p) := (paths i).length
  let paired (i q : Fin p) := i ≠ q ∧ 2 ≤ L i ∧ paths q = (paths i).reverse
  have symm {i q} (h : paired i q) : paired q i := by
    obtain ⟨different,long,rev⟩ := h
    refine ⟨different.symm,?_,?_⟩
    · simpa only [L,rev,List.length_reverse] using long
    · rw [rev,List.reverse_reverse]
  have unique {i q r} (h : paired i q) (k : paired i r) : q = r :=
    sameList_eq_of_full_two simple free (symm h).2.1 (h.2.2.trans k.2.2.symm)
  let selected : Finset (Fin p) := univ.filter fun i => ∃ q, i < q ∧ paired i q
  have sel {i q} (h : paired i q) (before : i < q) : i ∈ selected :=
    mem_filter.mpr ⟨mem_univ _,q,before,h⟩
  have somePartner (i : selected) : ∃ q, i.val < q ∧ paired i.val q := (mem_filter.mp i.property).2
  let partner (i : selected) : Fin p := (somePartner i).choose
  have pSpec (i : selected) : i.val < partner i ∧ paired i.val (partner i) :=
    (somePartner i).choose_spec
  have apartSets (i : selected) : partner i ∉ selected := by
    intro on
    obtain ⟨q,less,h⟩ := (mem_filter.mp on).2
    have same := unique h (symm (pSpec i).2)
    rw [same] at less
    exact (lt_asymm (pSpec i).1 less)
  have injective : Function.Injective partner := by
    intro i j equal
    apply Subtype.ext
    exact unique (symm (pSpec i).2) (equal.symm ▸ symm (pSpec j).2)
  have twice : 2*(∑ i ∈ selected, L i) ≤ ∑ i, L i := by
    let twiceRows := selected ∪ univ.image partner
    have separate : Disjoint selected (univ.image partner) := by
      refine disjoint_left.mpr ?_
      intro q on belongs
      obtain ⟨i,_,rfl⟩ := mem_image.mp belongs
      exact apartSets i on
    have counts : (∑ q ∈ univ.image partner, L q) = ∑ i ∈ selected, L i := by
      rw [sum_image (fun _ _ _ _ eq => injective eq),← selected.sum_coe_sort]
      apply sum_congr rfl
      intro i _
      have same : paths (partner i) = (paths i.val).reverse := (pSpec i).2.2.2
      simp only [L,same,List.length_reverse]
    calc
      _ = ∑ i ∈ twiceRows, L i := by rw [sum_union separate,counts,two_mul]
      _ ≤ ∑ i, L i := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have colors (i : Fin p) := exists_heavy_complementary_block_color width (L i) widthPos
  let keep (i : Fin p) := (colors i).choose
  let pieces := splitListPaths paths width
  let J := ListBlockIndex paths width
  let paid : Finset (Fin p × ℕ) :=
    selected.biUnion fun i =>
      ((univ : Finset (Fin (L i))) \ keep i).image (fun k => (i,k.val))
  let deleted : Finset (J × Fin n) :=
    (pieceIncidences pieces univ).filter fun a => a.1.fst ∈ selected ∧
      ¬ ∃ k ∈ keep a.1.fst, k.val = (paths a.1.fst).idxOf a.2
  refine ⟨deleted,?_,?_⟩
  · apply noCrossedParentReturnUpTo_one_iff_mirror.mpr
    intro i j q x y same apart forward reverse onX onY
    have qOld : Before paths q.fst y x := splitPath_step simple
      (listBefore_of_sublist (List.filter_sublist.nodup (simple q.fst))
        (erasePieceIncidences_sublist _ _ _) reverse)
    have fit : 2 ≤ L i.fst := by
      have lt := List.idxOf_lt_length_of_mem forward.2.1
      have ordered := forward.2.2
      dsimp [L]
      omega
    have h : paired i.fst q.fst := ⟨apart,fit,exactReverse apart forward qOld⟩
    have reflect := h.2.2
    let kept := erasePieceIncidences pieces deleted
    have selectedMem {j : J} {v : Fin n} (live : v ∈ kept j) (on : j.fst ∈ selected) :
        ∃ k ∈ keep j.fst, k.val = (paths j.fst).idxOf v := by
      by_contra notKept
      have ⟨present,fresh⟩ := mem_erasePieceIncidences.mp live
      exact fresh (mem_filter.mpr ⟨mem_pieceIncidences.mpr ⟨mem_univ _,present⟩,on,notKept⟩)
    have agrees {i : Fin p} {x y : Fin n} (onX : x ∈ paths i) (onY : y ∈ paths i)
        (keptX : ∃ k ∈ keep i, k.val = (paths i).idxOf x)
        (keptY : ∃ k ∈ keep i, k.val = (paths i).idxOf y) :
        ((paths i).idxOf x/width = (paths i).idxOf y/width ↔
          (paths i).reverse.idxOf x/width = (paths i).reverse.idxOf y/width) := by
      obtain ⟨rx,insideX,rankX⟩ := keptX
      obtain ⟨ry,insideY,rankY⟩ := keptY
      have equality := (colors i).choose_spec.2 rx insideX ry insideY
      simpa only [rankX,rankY,list_idxOf_reverse_of_nodup (simple i) onX,
        list_idxOf_reverse_of_nodup (simple i) onY,L] using equality
    have qSame : (paths q.fst).idxOf x/width = (paths q.fst).idxOf y/width :=
      (mem_localPathBlock.mp (mem_erasePieceIncidences.mp reverse.2.1).1).2.trans
        (mem_localPathBlock.mp (mem_erasePieceIncidences.mp reverse.1).1).2.symm
    have indexSame : (paths i.fst).idxOf x/width = (paths i.fst).idxOf y/width := by
      rcases lt_or_gt_of_ne apart with before | after
      · have chosen := sel h before
        have fromI := selectedMem onX chosen
        have fromJ := selectedMem onY (same ▸ chosen)
        exact (agrees forward.1 forward.2.1 fromI (same.symm ▸ fromJ)).mpr (reflect ▸ qSame)
      · have chosen := sel (symm h) after
        exact (symm h).2.2 ▸ (agrees qOld.2.1 qOld.1
          (selectedMem reverse.2.1 chosen) (selectedMem reverse.1 chosen)).mp qSame
    have left := (mem_localPathBlock.mp (mem_erasePieceIncidences.mp onX).1).2
    have right := (mem_localPathBlock.mp (mem_erasePieceIncidences.mp onY).1).2
    have moved := congrArg (fun r => (paths r).idxOf y/width) same
    exact same_path_block same (left.symm.trans (indexSame.trans (moved.trans right)))
  · have bound : deleted.card ≤ paid.card := by
      have present (a : J × Fin n) (ha : a ∈ deleted) : a.2 ∈ paths a.1.fst :=
        (mem_localPathBlock.mp (mem_pieceIncidences.mp (mem_filter.mp ha).1).2).1
      refine card_le_card_of_injOn (fun a : J × Fin n => (a.1.fst,(paths a.1.fst).idxOf a.2)) ?_ ?_
      · intro a on
        have ⟨pick,notKept⟩ := (mem_filter.mp on).2
        let k : Fin (L a.1.fst) := ⟨(paths a.1.fst).idxOf a.2,List.idxOf_lt_length_of_mem (present a on)⟩
        refine mem_biUnion.mpr ⟨a.1.fst,pick,mem_image.mpr ⟨k,mem_sdiff.mpr ⟨mem_univ _,?_⟩,rfl⟩⟩
        exact fun h => notKept ⟨_,h,rfl⟩
      · intro a ha b hb equal
        have same : a.1.fst = b.1.fst := congrArg Prod.fst equal
        have rankEq : (paths a.1.fst).idxOf a.2 = (paths b.1.fst).idxOf b.2 :=
          congrArg Prod.snd equal
        have vertexEq : a.2 = b.2 :=
          (List.idxOf_inj (present a ha)).mp (rankEq.trans (congrArg (fun r => (paths r).idxOf b.2) same.symm))
        have ablock := (mem_localPathBlock.mp (mem_pieceIncidences.mp (mem_filter.mp ha).1).2).2
        have bblock := (mem_localPathBlock.mp (mem_pieceIncidences.mp (mem_filter.mp hb).1).2).2
        exact Prod.ext (same_path_block same (ablock.symm.trans ((congrArg (fun r => r/width) rankEq).trans bblock))) vertexEq
    have sumBound : 2*paid.card ≤ ∑ i ∈ selected, L i := by
      have counts : paid.card ≤ ∑ i ∈ selected, ((univ : Finset (Fin (L i))) \ keep i).card := by
        calc
          _ ≤ ∑ i ∈ selected, (((univ : Finset (Fin (L i))) \ keep i).image (fun k => (i,k.val))).card :=
            card_biUnion_le
          _ ≤ _ := sum_le_sum fun _ _ => card_image_le
      rw [show 2*paid.card = paid.card+paid.card by omega]
      refine (Nat.add_le_add counts counts).trans ?_
      rw [← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      have all := card_sdiff_add_card_eq_card (subset_univ (keep i))
      rw [card_univ,Fintype.card_fin] at all
      have half : L i ≤ 2*(keep i).card := (colors i).choose_spec.1
      omega
    change 4*deleted.card ≤ ∑ i, L i
    omega

end OnlineReachabilityPreservers
