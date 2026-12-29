import PublicGoods.AffineRows
set_option autoImplicit false
namespace PublicGoods.Exact
variable {n : ℕ}

def Holds (rs : List (Row n)) (x : RV n) (z : ℝ) := ∀ r ∈ rs, z ≤ r.eval x
def posRows (i : Fin n) (rs : List (Row n)) := rs.filter fun r => decide (0 < r.coeff i)
def negRows (i : Fin n) (rs : List (Row n)) := rs.filter fun r => decide (r.coeff i < 0)

def cut (i : Fin n) (rs : List (Row n)) :=
  rs.map (fun r => r.endpoint i) ++
    (posRows i rs ×ˢ negRows i rs).map (fun p => Row.combine p.1 p.2 i)

theorem cut_length (i : Fin n) (rs : List (Row n)) :
    (cut i rs).length ≤ rs.length + rs.length * rs.length := by
  simp only [cut,List.length_append,List.length_map,List.length_product]
  exact Nat.add_le_add_left (Nat.mul_le_mul (List.length_filter_le _ _) (List.length_filter_le _ _)) _

theorem cut_iff {i : Fin n} {rs : List (Row n)} {x : RV n} {z : ℝ} :
    Holds (cut i rs) x z ↔
    (∀ r ∈ rs, z ≤ (r.freeze i 0).eval x + max (r.coeff i : ℝ) 0) ∧
    ∀ r ∈ rs, 0 < r.coeff i → ∀ s ∈ rs, s.coeff i < 0 →
      z * ((r.coeff i : ℝ) + -(s.coeff i : ℝ)) ≤
        -(s.coeff i : ℝ)*(r.freeze i 0).eval x + (r.coeff i : ℝ)*(s.freeze i 0).eval x := by
  have h (r s : Row n) (hr : 0 < r.coeff i) (hs : s.coeff i < 0) :
      0 < (r.coeff i : ℝ) + -(s.coeff i : ℝ) :=
    add_pos (Rat.cast_pos.mpr hr) (neg_pos.mpr (Rat.cast_lt_zero.mpr hs))
  simp only [Holds,cut,List.forall_mem_append,List.forall_mem_map,Row.eval_endpoint,
    Prod.forall,List.mem_product,posRows,negRows,List.mem_filter,decide_eq_true_eq,Row.eval_combine]
  constructor
  · rintro ⟨he,hp⟩
    exact ⟨he,fun r hr pr s hs ps => (le_div_iff₀ (h r s pr ps)).mp (hp r s ⟨⟨hr,pr⟩,hs,ps⟩)⟩
  rintro ⟨he,hp⟩
  refine ⟨he,?_⟩
  rintro r s ⟨⟨hr,pr⟩,hs,ps⟩
  exact (le_div_iff₀ (h r s pr ps)).mpr (hp r hr pr s hs ps)

theorem mul_bounds (p t : ℝ) (h : 0 ≤ t) (k : t ≤ 1) :
    min p 0 ≤ p*t ∧ p*t ≤ max p 0 := by
  rcases le_total p 0 with hp|hp
  · rw [min_eq_left hp,max_eq_right hp]
    exact ⟨by simpa using mul_le_mul_of_nonpos_left k hp, mul_nonpos_of_nonpos_of_nonneg hp h⟩
  rw [min_eq_right hp,max_eq_left hp]
  exact ⟨mul_nonneg hp h,by simpa using mul_le_mul_of_nonneg_left k hp⟩

theorem project {rs : List (Row n)} {x : RV n} {z : ℝ} (i : Fin n) (hx : x ∈ Box)
    (hz : Holds rs x z) : Holds (cut i rs) (Function.update x i 0) z := by
  rw [cut_iff]
  simp only [Row.frozen_update]
  have e (r : Row n) (hr : r ∈ rs) := (hz r hr).trans_eq (r.decompose x i)
  refine ⟨fun r hr => (e r hr).trans (add_le_add_right (mul_bounds _ _ (hx.1 i) (hx.2 i)).2 _),?_⟩
  intro r hr pr s hs ps
  have a := mul_le_mul_of_nonneg_left (e r hr) (neg_nonneg.mpr (Rat.cast_nonpos.mpr ps.le : (s.coeff i : ℝ) ≤ 0))
  have b := mul_le_mul_of_nonneg_left (e s hs) (Rat.cast_nonneg.mpr pr.le : 0 ≤ (r.coeff i : ℝ))
  linarith only [a,b]

end PublicGoods.Exact
