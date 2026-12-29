import PublicGoods.MarginGrid
set_option autoImplicit false
namespace PublicGoods.Exact
open Economy
variable {n k : ℕ}

theorem grid_all (D : Data n k) (ids : List (Fin n)) (x : QV n) (P : Tagged (n*n) n → Prop) :
    (∀ r ∈ grid D ids x, P r) ↔
      (∀ i : ids.toFinset, ∀ l, P (diagTag D x i l)) ∧
      (∀ i j : ids.toFinset, i ≠ j → P (crossTag x i j)) := by
  simp only [grid,List.forall_mem_append,List.forall_mem_map,Prod.forall,List.mem_product,
    List.mem_finRange,and_true,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨hd,hc⟩
    exact ⟨fun i l => hd i l (List.mem_toFinset.mp i.prop),
      fun i j he => hc i j ⟨⟨List.mem_toFinset.mp i.prop,List.mem_toFinset.mp j.prop⟩,
        fun e => he (Subtype.ext e)⟩⟩
  rintro ⟨hd,hc⟩
  exact ⟨fun i l hi => hd ⟨i,List.mem_toFinset.mpr hi⟩ l,
    fun i j h => hc ⟨i,List.mem_toFinset.mpr h.1.1⟩ ⟨j,List.mem_toFinset.mpr h.1.2⟩
      (fun e => h.2 (congrArg Subtype.val e))⟩

theorem diag_eval (D : Data n k) (x : QV n) (i : Fin n) (l : Fin (k+1)) (t : RV (n*n)) :
    (diagTag D x i l).row.eval t =
      (D i l).eval (liftQ x * slice t i) - pay D (liftQ x) i := by
  simp only [diagTag,lane_eval,eval_scale,Row.eval_shift,cast_pay]

noncomputable def gameMargin (D : Data n k) (hd : Valid D) (S : Finset (Fin n))
    (x : QV n) (t : RV (n*n)) :=
  ((economy D hd).project S).margin (restrict S (liftQ x)) (fromGrid S x t)

theorem diag_margin (D : Data n k) (hd : Valid D) (ids : List (Fin n))
    (x : QV n) (hf : Free ids (liftQ x)) (t : RV (n*n)) (i : ids.toFinset) :
    gameMargin D hd ids.toFinset x t i i =
    pay D (liftQ x * slice t i.val) i.val - pay D (liftQ x) i.val := by
  have hs : Supported (ids.toFinset : Set (Fin n)) (liftQ x) :=
    fun j hj => hf j (fun h => hj (List.mem_toFinset.mpr h))
  have hs' : Supported (ids.toFinset : Set (Fin n)) (liftQ x * slice t i.val) :=
    fun j hj => by simp [hs j hj]
  simp only [gameMargin,margin,↓reduceIte,fromGrid,economy]
  change pay D (pad ids.toFinset (restrict ids.toFinset _)) i.val -
    pay D (pad ids.toFinset (restrict ids.toFinset _)) i.val = _
  rw [pad_restrict _ hs',pad_restrict _ hs]

theorem cross_margin (D : Data n k) (hd : Valid D) (S : Finset (Fin n))
    (x : QV n) (t : RV (n*n)) (i j : S) (he : i ≠ j) :
    gameMargin D hd S x t i j = (crossTag x i j).row.eval t := by
  rw [cross_eval]
  simp [gameMargin,margin,he,fromGrid,restrict]

theorem grid_iff (D : Data n k) (hd : Valid D) (ids : List (Fin n)) (x : QV n)
    (hf : Free ids (liftQ x)) (t : RV (n*n)) (z : ℝ) :
    Holds ((grid D ids x).map Tagged.row) t z ↔
      ∀ i j, z ≤ gameMargin D hd ids.toFinset x t i j := by
  rw [Holds,List.forall_mem_map,grid_all]
  constructor
  · rintro ⟨hdg,hcr⟩ i j
    by_cases he : i = j
    · subst j
      rw [diag_margin _ _ _ _ hf,le_sub_iff_add_le,le_pay]
      intro l
      exact le_sub_iff_add_le.mp ((hdg i l).trans_eq (diag_eval _ _ _ _ _))
    rw [cross_margin _ _ _ _ _ _ _ he]
    exact hcr i j he
  intro h
  refine ⟨fun i l => ?_,fun i j he => (h i j).trans_eq (cross_margin _ _ _ _ _ _ _ he)⟩
  rw [diag_eval]
  exact ((h i i).trans_eq (diag_margin _ _ _ _ hf _ i)).trans
    (sub_le_sub (pay_le _ _ _ l) le_rfl)
end PublicGoods.Exact
