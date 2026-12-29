import PublicGoods.Project
set_option autoImplicit false
namespace PublicGoods.Exact
variable {n : ℕ}

def root (i : Fin n) (x : QV n) (z : ℚ) (r : Row n) :=
  (z - (r.freeze i 0).evalQ x) / r.coeff i

def candidates (i : Fin n) (rs : List (Row n)) (x : QV n) (z : ℚ) :=
  0 :: (posRows i rs).map (root i x z)

def recover (i : Fin n) (rs : List (Row n)) (x : QV n) (z : ℚ) :=
  (candidates i rs x z).max (by simp [candidates])

theorem lift_update (x : QV n) (i : Fin n) (t : ℚ) :
    liftQ (Function.update x i t) = Function.update (liftQ x) i (t : ℝ) := by
  ext j
  by_cases h : j = i <;> simp [liftQ,h]

theorem restore {i : Fin n} {rs : List (Row n)} {x : QV n} {z : ℚ}
    (h : Holds (cut i rs) (liftQ x) z) :
    0 ≤ (recover i rs x z : ℝ) ∧ (recover i rs x z : ℝ) ≤ 1 ∧
    Holds rs (liftQ (Function.update x i (recover i rs x z))) z := by
  obtain ⟨he,hp⟩ := cut_iff.mp h
  have hm : recover i rs x z ∈ candidates i rs x z := List.max_mem _
  have hi (t : ℚ) (ht : t ∈ candidates i rs x z) :
      (t : ℝ) ≤ 1 ∧ ∀ s ∈ rs, s.coeff i ≤ 0 →
      (z : ℝ) ≤ (s.freeze i 0).eval (liftQ x) + s.coeff i * (t : ℝ) := by
    simp only [candidates,List.mem_cons,List.mem_map,posRows,List.mem_filter,decide_eq_true_eq] at ht
    rcases ht with rfl | ⟨r,⟨hr,pr⟩,rfl⟩
    · refine ⟨by simp,fun s hs ps => ?_⟩
      simpa [max_eq_right (Rat.cast_nonpos.mpr ps : (s.coeff i : ℝ) ≤ 0)] using he s hs
    have p : (0 : ℝ) < r.coeff i := Rat.cast_pos.mpr pr
    simp only [root,Rat.cast_div,Rat.cast_sub,Row.cast_eval]
    constructor
    · rw [div_le_iff₀ p]
      have a := he r hr
      rw [max_eq_left p.le] at a
      linarith
    intro s hs ps
    rcases ps.eq_or_lt with e | hn
    · simpa [e] using he s hs
    have b := hp r hr pr s hs hn
    field_simp
    linarith only [b]
  obtain ⟨hu,hn⟩ := hi _ hm
  refine ⟨Rat.cast_nonneg.mpr (List.le_max_of_mem (by simp [candidates] : (0:ℚ) ∈ candidates i rs x z)),hu,?_⟩
  intro r hr
  rw [lift_update,Row.eval_update]
  rcases le_or_gt (r.coeff i) 0 with pr|pr
  · exact hn r hr pr
  have hm' : root i x z r ∈ candidates i rs x z :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr,decide_eq_true pr⟩,rfl⟩)
  have hb : (root i x z r : ℝ) ≤ recover i rs x z := Rat.cast_le.mpr (List.le_max_of_mem hm')
  rw [root,Rat.cast_div,Rat.cast_sub,Row.cast_eval,div_le_iff₀ (Rat.cast_pos.mpr pr)] at hb
  linarith only [hb]

end PublicGoods.Exact
