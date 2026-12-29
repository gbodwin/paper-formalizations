import PublicGoods.Tagged
set_option autoImplicit false
namespace PublicGoods.Exact
variable {n m : ℕ} {S : Finset (Fin n)}

def Tracked (S : Finset (Fin n)) (M : Rows S) (x : RV m) (r : Tagged m n) :=
  Monotone (price S r.tag) ∧ price S r.tag 1 = 1 ∧ price S r.tag M ≤ r.row.eval x

theorem tracked_cut {M : Rows S} {x : RV m} {rs : List (Tagged m n)}
    (i : Fin m) (hx : x ∈ Box) (h : ∀ r ∈ rs, Tracked S M x r) :
    ∀ r ∈ markedCut i rs, Tracked S M (Function.update x i 0) r := by
  simp only [markedCut,List.forall_mem_append,List.forall_mem_map,Prod.forall,List.mem_product,
    List.mem_filter,decide_eq_true_eq,Tracked]
  constructor
  · intro r hr
    obtain ⟨hm,he,hu⟩ := h r hr
    refine ⟨hm,he,hu.trans ?_⟩
    rw [Row.eval_endpoint,Row.frozen_update,Row.decompose r.row x i]
    exact add_le_add_right (mul_bounds _ _ (hx.1 i) (hx.2 i)).2 _
  rintro r s ⟨⟨hr,pr⟩,hs,ps⟩
  obtain ⟨mr,er,ur⟩ := h r hr
  obtain ⟨ms,es,us⟩ := h s hs
  have pp : (0:ℝ) < r.row.coeff i := Rat.cast_pos.mpr pr
  have pq : (0:ℝ) < -(s.row.coeff i : ℝ) := neg_pos.mpr (Rat.cast_lt_zero.mpr ps)
  have hd := add_pos pp pq
  refine ⟨?_,?_,?_⟩
  · intro Y Z hl
    rw [price_blend,price_blend,Rat.cast_neg]
    exact div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left (mr hl) pq.le)
      (mul_le_mul_of_nonneg_left (ms hl) pp.le)) hd.le
  · rw [price_blend,Rat.cast_neg,er,es,mul_one,mul_one,add_comm,div_self hd.ne']
  rw [price_blend,Rat.cast_neg,Row.eval_combine,Row.frozen_update,Row.frozen_update]
  apply div_le_div_of_nonneg_right _ hd.le
  rw [Row.decompose r.row x i] at ur
  rw [Row.decompose s.row x i] at us
  linarith only [mul_le_mul_of_nonneg_left ur pq.le,mul_le_mul_of_nonneg_left us pp.le]

theorem tracked_end {M : Rows S} {x : RV m} {rs : List (Tagged m n)}
    (ids : List (Fin m)) (hx : x ∈ Box) (hf : Free ids x) (h : ∀ r ∈ rs, Tracked S M x r) :
    ∀ r ∈ eliminate ids rs, Tracked S M 0 r := by
  induction ids generalizing x rs with
  | nil =>
    have he : x = 0 := by ext j; exact hf j (by simp)
    subst x
    exact h
  | cons i ids ih =>
    refine ih (extend_point i hx hf le_rfl zero_le_one).1 ?_ (tracked_cut i hx h)
    intro j hj
    by_cases e : j = i
    · simp [e]
    simp [e,hf j (by simp [e,hj])]

def dualQ (rs : List (Tagged m n)) := pick (eliminate (List.finRange m) rs)

theorem dual_bound (rs : List (Tagged m n))
    (hn : ∀ t ∈ Box, ∀ z : ℚ, 0 < z → ¬ Holds (rs.map Tagged.row) t z)
    (M : Rows S) (x : RV m) (hx : x ∈ Box) (h : ∀ r ∈ rs, Tracked S M x r) :
    Monotone (price S (dualQ rs)) ∧ price S (dualQ rs) 1 = 1 ∧ price S (dualQ rs) M ≤ 0 := by
  have he : ¬∀ r ∈ eliminate (List.finRange m) rs, 0 < r.row.bias := by
    intro hh
    obtain ⟨t,ht,z,hz,hr⟩ := eliminate_positive _ _ hh
    exact hn _ ht _ hz hr
  obtain ⟨r,hr,hb,eq⟩ := pick_spec _ he
  obtain ⟨hm,h1,hl⟩ := tracked_end (List.finRange m) hx
    (fun i hi => False.elim (hi (List.mem_finRange i))) h r hr
  rw [dualQ,eq]
  exact ⟨hm,h1,hl.trans (by simpa [Row.eval] using (Rat.cast_nonpos.mpr hb : (r.row.bias : ℝ) ≤ 0))⟩
end PublicGoods.Exact
