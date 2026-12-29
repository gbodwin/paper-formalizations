import PathDiscrepancy.Ranks
/-! A polygonal drawing certificate. Vertices have integer abscissas.
Each increasing edge joins its specified ordinates at consecutive integers
by straight segments. A point at an integer abscissa belongs to the slab
on its right. Hence the tests below include every point of an open arc,
including bends. -/
namespace PathDiscrepancy.Grid
variable {V R : Type*} [Field R] [LinearOrder R]

def mix (a b t : R) := (1-t)*a + t*b

def openArc (i k j : ℕ) (t : R) :=
  i ≤ j ∧ j < k ∧ 0 ≤ t ∧ t < 1 ∧ (i < j ∨ 0 < t)

def sample (f : ℕ → R) (j : ℕ) (t : R) := mix (f j) (f (j+1)) t

structure Polygonal (a : V → V → Prop) (x : V → ℕ) (y : V → R)
    (f : V → V → ℕ → R) : Prop where
  distinct : ∀ u v, x u = x v → y u = y v → u = v
  ends : ∀ u v, a u v → x u < x v ∧ f u v (x u) = y u ∧ f u v (x v) = y v
  clear : ∀ u v, a u v → ∀ w, openArc (x u) (x v) (x w) (0:R) →
    sample (f u v) (x w) 0 ≠ y w
  disjoint : ∀ u v s z, a u v → a s z → ∀ j t,
    openArc (x u) (x v) j t → openArc (x s) (x z) j t →
    sample (f u v) j t = sample (f s z) j t → u = s ∧ v = z

variable [IsStrictOrderedRing R]
theorem mix_strict {a b x y t : R}
    (ta : 0 ≤ t) (tb : t < 1) (xa : x ≤ a) (xb : x < b)
    (start : x < a ∨ 0 < t) (ay : a < y) (by' : b ≤ y) :
    x < mix a b t ∧ mix a b t < y := by
  have p := sub_pos.mpr tb
  have left : 0 < (1-t)*(a-x) + t*(b-x) := by
    rcases start with h|h
    · exact add_pos_of_pos_of_nonneg (mul_pos p (sub_pos.mpr h))
        (mul_nonneg ta (sub_nonneg.mpr xb.le))
    exact add_pos_of_nonneg_of_pos (mul_nonneg p.le (sub_nonneg.mpr xa))
      (mul_pos h (sub_pos.mpr xb))
  have right := add_pos_of_pos_of_nonneg (mul_pos p (sub_pos.mpr ay))
    (mul_nonneg ta (sub_nonneg.mpr by'))
  unfold mix
  constructor <;> linarith only [left,right]

open Finset
variable {C : Finset R}

omit [Field R] [IsStrictOrderedRing R] in
theorem rank_exists {y : R} (hy : y ∈ C) (i : ℕ) (bound : i ≤ rank C y) :
    ∃ z ∈ C, rank C z = i := by
  classical
  induction i with
  | zero =>
    obtain ⟨z,hz,first⟩ := exists_min_image C id ⟨y,hy⟩
    refine ⟨z,hz,?_⟩
    have empty : C.filter (fun r => r < z) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro r hr
      exact (mem_filter.mp hr).2.not_ge (first _ (mem_filter.mp hr).1)
    rw [rank,empty,card_empty]
  | succ i ih =>
    obtain ⟨z,hz,eq⟩ := ih (by omega)
    have zy : z < y := by
      by_contra! h
      rcases h.eq_or_lt with rfl|lt
      · omega
      have := rank_strict hy lt
      omega
    obtain ⟨r,hr,first⟩ := exists_min_image (C.filter (fun u => z < u)) id
      ⟨y,mem_filter.mpr ⟨hy,zy⟩⟩
    refine ⟨r,(mem_filter.mp hr).1,?_⟩
    rw [rank_next hz (mem_filter.mp hr).2 (fun u hu zu ur =>
      ur.not_ge (first _ (mem_filter.mpr ⟨hu,zu⟩))),eq]

omit [IsStrictOrderedRing R] in
theorem ordered_coords {y : R} (hy : y ∈ C) {i j : ℕ} (lt : i < j) (le : j ≤ rank C y) :
    coord C i < coord C j := by
  obtain ⟨u,hu,ui⟩ := rank_exists hy i (lt.le.trans le)
  obtain ⟨v,hv,vj⟩ := rank_exists hy j le
  rw [← ui,← vj,coord_rank hu,coord_rank hv]
  by_contra! h
  rcases h.eq_or_lt with rfl|less
  · omega
  have := rank_strict hv less
  omega

noncomputable def project (C : Finset R) (j : ℕ) (t : R) :=
  mix (coord C (j/2)) (coord C ((j+1)/2)) t

theorem between {u v : Site C} {j : ℕ} {t : R}
    (h : openArc (2*level u+1) (2*level v) j t) :
    u.1.val < project C j t ∧ project C j t < v.1.val := by
  obtain ⟨a,b,ta,tb,st⟩ := h
  have lu : coord C (level u) = u.1.val := coord_rank u.1.property
  have lv : coord C (level v) = v.1.val := coord_rank v.1.property
  have sm : ∀ i k, i < k → k ≤ level v → coord C i < coord C k :=
    fun _ _ h g => ordered_coords v.1.property h g
  rw [← lu,← lv]
  apply mix_strict ta tb
  · rcases (show level u ≤ j/2 by omega).eq_or_lt with e|l
    · rw [e]
    exact (sm _ _ l (by omega)).le
  · exact sm _ _ (by omega) (by omega)
  · rcases st with lt|ht
    · exact .inl (sm _ _ (by omega) (by omega))
    exact .inr ht
  · exact sm _ _ (by omega) le_rfl
  rcases (show (j+1)/2 ≤ level v by omega).eq_or_lt with e|l
  · rw [e]
  exact (sm _ _ l le_rfl).le

end PathDiscrepancy.Grid
