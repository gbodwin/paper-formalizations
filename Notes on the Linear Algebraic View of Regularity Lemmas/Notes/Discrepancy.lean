import Notes.Partition

noncomputable section
namespace Notes
open Finset
open scoped Classical
variable {V : Type*}

def err (A : Mat V V) (q : Pair V) (c : ℝ) :=
  |rect A q.1 q.2 - c * q.1.card * q.2.card|

def loss (A : Mat V V) (p : Pair V) : ℝ → ℝ :=
  (p.1.powerset ×ˢ p.2.powerset).sup'
    (p.1.powerset_nonempty.product p.2.powerset_nonempty) (err A)

def disc (A : Mat V V) (p : Pair V) := sInf (Set.range (loss A p))

theorem worst (A : Mat V V) (p : Pair V) (c : ℝ) :
    ∃ q : Pair V, q.1 ⊆ p.1 ∧ q.2 ⊆ p.2 ∧ loss A p c = err A q c := by
  rw [loss,Finset.sup'_apply]
  obtain ⟨q,hq,eq⟩ := exists_mem_eq_sup' (p.1.powerset_nonempty.product p.2.powerset_nonempty)
    (fun q => err A q c)
  exact ⟨q,mem_powerset.mp (mem_product.mp hq).1,mem_powerset.mp (mem_product.mp hq).2,eq⟩

theorem loss_nn (A : Mat V V) (p : Pair V) (c : ℝ) : 0 ≤ loss A p c := by
  obtain ⟨q,_,_,eq⟩ := worst A p c
  rw [eq]
  exact abs_nonneg _

theorem disc_nn (A : Mat V V) (p : Pair V) : 0 ≤ disc A p :=
  le_csInf (Set.range_nonempty _) (by rintro _ ⟨c,rfl⟩; exact loss_nn _ _ _)

theorem disc_le (A : Mat V V) (p : Pair V) (c : ℝ) : disc A p ≤ loss A p c :=
  csInf_le ⟨0,by rintro _ ⟨x,rfl⟩; exact loss_nn _ _ _⟩ (Set.mem_range_self c)

theorem minimum (A : Mat V V) (p : Pair V) : ∃ c, loss A p c = disc A p := by
  suffices ∃ c, ∀ t, loss A p c ≤ loss A p t by
    obtain ⟨c,h⟩ := this
    exact ⟨c,le_antisymm (le_csInf (Set.range_nonempty _) (by rintro _ ⟨t,rfl⟩; exact h _))
      (disc_le A p c)⟩
  by_cases h : p.1.Nonempty ∧ p.2.Nonempty
  · obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := h
    let R := |A x y| + loss A p 0
    have hc : Continuous (loss A p) := by
      apply Continuous.finset_sup'
      intro i _
      unfold err
      fun_prop
    have hr : 0 ∈ Set.Icc (-R) R := by
      have hn : 0 ≤ R := add_nonneg (abs_nonneg _) (loss_nn _ _ _)
      exact ⟨neg_nonpos.mpr hn,hn⟩
    obtain ⟨c,_,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0,hr⟩ hc.continuousOn
    refine ⟨c,fun t => ?_⟩
    by_cases ht : loss A p 0 ≤ loss A p t
    · exact (hmin hr).trans ht
    have hs : |A x y - t| ≤ loss A p t := by
      rw [loss,Finset.sup'_apply]
      have hm : (({x},{y}) : Pair V) ∈ p.1.powerset ×ˢ p.2.powerset := by simp [hx,hy]
      have ht' : |A x y - t| = err A ({x},{y}) t := by simp [err,rect]
      rw [ht']
      exact le_sup' (fun q => err A q t) hm
    apply hmin
    rw [Set.mem_Icc, ← abs_le]
    unfold R
    have hle := abs_sub (A x y) (A x y - t)
    rw [sub_sub_cancel] at hle
    linarith
  · refine ⟨0,fun t => le_trans ?_ (loss_nn _ _ t)⟩
    obtain ⟨q,hs,ht,eq⟩ := worst A p 0
    rw [eq]
    rcases not_and_or.mp h with hn | hn
    · have hz := subset_empty.mp (hs.trans_eq (not_nonempty_iff_eq_empty.mp hn))
      simp [err,rect,hz]
    · have hz := subset_empty.mp (ht.trans_eq (not_nonempty_iff_eq_empty.mp hn))
      simp [err,rect,hz]

variable [Fintype V]

theorem single_test (A B : Mat V V) (p : Pair V) (c : ℝ)
    (hb : ∀ x ∈ p.1, ∀ y ∈ p.2, B x y = c) :
    ∃ M : Mat V V, Cut 1 M ∧ disc A p ≤ (frob V V).dot M (A-B) ∧
      ∀ x y, |M x y| ≤ 1 ∧ (M x y ≠ 0 → x ∈ p.1 ∧ y ∈ p.2) := by
  obtain ⟨⟨S,T⟩,hs,ht,eq⟩ := worst A p c
  have he : disc A p ≤ |rect (A-B) S T| := by
    have hd := (disc_le A p c).trans_eq eq
    have hc : rect B S T = c * S.card * T.card := by
      calc
        _ = ∑ _x ∈ S, ∑ _y ∈ T, c := sum_congr rfl fun x hx =>
          sum_congr rfl fun y hy => hb x (hs hx) y (ht hy)
        _ = _ := by simp; ring
    have hr : rect (A-B) S T = rect A S T - rect B S T := by
      simp [rect, sum_sub_distrib]
    rw [hr,hc]
    exact hd
  let r : ℝ := if 0 ≤ rect (A-B) S T then 1 else -1
  refine ⟨_,cut_one S T r,?_,?_⟩
  · rw [Geometry.scale,dot_box]
    unfold r
    split
    · rename_i h
      rw [abs_of_nonneg h] at he
      simpa
    · rename_i h
      rw [abs_of_neg (lt_of_not_ge h)] at he
      simpa
  · intro x y
    by_cases h : x ∈ S ∧ y ∈ T
    · have h' : |r| ≤ 1 := by unfold r; split <;> norm_num
      simpa [box,h] using And.intro h' (show r ≠ 0 → x ∈ p.1 ∧ y ∈ p.2 from
        fun _ => ⟨hs h.1,ht h.2⟩)
    · simp [box,h]

theorem sum_dot {ι : Type*} (s : Finset ι) (f : ι → Mat V V) (R : Mat V V) :
    (frob V V).dot (∑ i ∈ s, f i) R = ∑ i ∈ s, (frob V V).dot (f i) R := by
  induction s using Finset.induction_on with
  | empty => simp [Geometry.zero_left]
  | @insert i s h ih => rw [sum_insert h,sum_insert h,Geometry.add,ih]

theorem lemma8 (A B : Mat V V) {P : Parts V} (hp : Separated P)
    {c : Pair V → ℝ} (hb : OnBlocks B P c) :
    ∑ p ∈ P ×ˢ P, disc A p ≤ (Fintype.card V : ℝ) * topCut (P.card^2) (A-B) := by
  have hex (p : Pair V) (h : p ∈ P ×ˢ P) := single_test A B p (c p)
    (hb _ (mem_product.mp h).1 _ (mem_product.mp h).2)
  choose! M hm hd hs using hex
  let N := ∑ p ∈ P ×ˢ P, M p
  have hn : Cut (P.card^2) N := by
    simpa [sq, N] using cost_sum (boxes V V) (P ×ˢ P) M hm
  have hentry (x y : V) : |N x y| ≤ 1 := by
    unfold N
    rw [Matrix.sum_apply]
    by_cases he : ∃ p ∈ P ×ˢ P, M p x y ≠ 0
    · obtain ⟨p,hp',h⟩ := he
      rw [sum_eq_single_of_mem p hp']
      · exact (hs p hp' x y).1
      intro q hq hne
      by_contra hz
      obtain ⟨hx,hy⟩ := (hs p hp' x y).2 h
      obtain ⟨hx',hy'⟩ := (hs q hq x y).2 hz
      exact hne (Prod.ext (same_part hp (mem_product.mp hq).1 (mem_product.mp hp').1 hx' hx)
        (same_part hp (mem_product.mp hq).2 (mem_product.mp hp').2 hy' hy))
    · push Not at he
      simp [sum_eq_zero he]
  have hsize : F N ≤ (Fintype.card V : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    change (∑ x, ∑ y, N x y * N x y) ≤ _
    calc
      _ ≤ ∑ _x : V, ∑ _y : V, (1 : ℝ) := by
        refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
        simpa [sq] using pow_le_pow_left₀ (abs_nonneg _) (hentry x y) 2
      _ = _ := by simp [sq]
  calc
    _ ≤ ∑ p ∈ P ×ˢ P, (frob V V).dot (M p) (A-B) := sum_le_sum hd
    _ = (frob V V).dot N (A-B) := (sum_dot _ _ _).symm
    _ ≤ _ := by
      rw [mul_comm]
      exact (le_abs_self _).trans (((frob V V).test (atomic (boxes V V)) hn (A-B)).trans
        (mul_le_mul_of_nonneg_left hsize (Geometry.restricted_nn ..)))
end Notes
