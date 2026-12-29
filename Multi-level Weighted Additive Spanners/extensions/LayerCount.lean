import Purchases
namespace Layer
open MLWAS Finset
open scoped Classical
noncomputable section
variable {l : ℕ}

theorem encode_lane {r : ℕ} (h : r < l) {i j : J l} (he : point i r = point j r) :
    side i r = side j r := by
  rw [point,dite_eq_left h,point,dite_eq_left h,row,row] at he
  simp at he
  exact Prod.ext he.1 he.2

theorem distinct_arc {i j : J l} {r s : ℕ} (a : r+1 < l) (b : s+1 < l)
    (e : arc i r = arc j s) : i = j ∧ r = s := by
  have x := point_level i r (by omega)
  have y := point_level i (r+1) a.le
  have u := point_level j s (by omega)
  have v := point_level j (s+1) b.le
  rcases Sym2.eq_iff.mp e with ⟨p,q⟩|⟨p,q⟩
  · rw [p] at x
    have rs : r = s := by omega
    subst s
    have c := encode_lane (show r < l by omega) p
    have d := encode_lane a q
    refine ⟨(lanes l).injective ?_,rfl⟩
    by_cases h : r % 2 = 0
    · have hn : (r+1)%2 ≠ 0 := by omega
      simp [side,h,hn] at c d
      exact Prod.ext c d
    have hn : (r+1)%2 = 0 := by omega
    simp [side,h,hn] at c d
    exact Prod.ext d c
  rw [p] at x
  rw [q] at y
  omega

theorem lower {K : Edges (V l)} (h : ∀ i, path i ⊆ K) :
    4*l^8*(l-1) ≤ K.card := by
  let f : J l × ℕ → Sym2 (V l) := fun p => arc p.1 p.2
  have c : ((univ : Finset (J l)) ×ˢ range (l-1)).card = 4*l^8*(l-1) := by
    simp only [card_product,card_range,card_univ,J,P,X,T,Fintype.card_prod,Fintype.card_fin]
    ring
  rw [← c]
  apply card_le_card_of_injOn f
  · rintro ⟨i,r⟩ m
    have a := mem_range.mp (mem_product.mp m).2
    apply h i
    exact mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr
      ⟨r,mem_range.mpr (by change r < l-1 at a; omega),rfl⟩))
  · rintro ⟨i,r⟩ m ⟨j,s⟩ n e
    have a : r < l-1 := mem_range.mp (mem_product.mp m).2
    have b : s < l-1 := mem_range.mp (mem_product.mp n).2
    obtain ⟨a,b⟩ := distinct_arc (i := i) (j := j) (r := r) (s := s) (by omega) (by omega) e
    exact Prod.ext a b

def terms (l : ℕ) : Finset (V l) := univ.image src ∪ univ.image dst

theorem terminals (l : ℕ) : (terms l).card = 8*l^5 := by
  have a : Function.Injective (src (l := l)) := by
    intro x y e
    simp [src] at e
    exact Prod.ext e.1 e.2
  have b : Function.Injective (dst (l := l)) := by
    intro x y e
    simp [dst] at e
    exact Prod.ext e.1 e.2
  have d : Disjoint (univ.image (src (l := l))) (univ.image (dst (l := l))) := by
    apply disjoint_left.mpr
    intro v h m
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    obtain ⟨y,_,e⟩ := mem_image.mp m
    simp [dst,src] at e
  rw [terms,card_union_of_disjoint d,card_image_of_injective _ a,card_image_of_injective _ b]
  simp only [card_univ,X,T,P,Fintype.card_prod,Fintype.card_fin]
  ring

theorem vertices (l : ℕ) : Fintype.card (V l) = 16*l^5+1 := by
  simp [V,C,P,T]
  ring

theorem threshold (l : ℕ) : printed (graph l) (terms l) = 4*l^3 := by
  rw [printed,terminals]
  change ⌈Real.sqrt ((↑(8*l^5:ℕ):ℝ)*↑(2*l:ℕ))⌉₊ = _
  have e : (↑(8*l^5:ℕ):ℝ)*↑(2*l:ℕ) = ((↑(4*l^3:ℕ):ℝ))^2 := by push_cast; ring
  rw [e,Real.sqrt_sq (by positivity),Nat.ceil_natCast]

theorem legal (j : J l) :
    (pair j).1 ∈ terms l ∧ (pair j).2 ∈ terms l ∧ (pair j).1 ≠ (pair j).2 := by
  exact ⟨mem_union_left _ (mem_image.mpr ⟨j.1,mem_univ _,rfl⟩),
    mem_union_right _ (mem_image.mpr ⟨(j.2.1,slot j),mem_univ _,rfl⟩),by simp [pair,src,finish,dst]⟩

theorem no_reverse (i j : J l) : pair i ≠ (pair j).swap := by simp [pair,src,finish,dst]

theorem scale_failure (c : ℕ) (large : 2601*c^2 < l) (hl : 2 ≤ l) :
    (c:ℝ)*Fintype.card (V l)*(graph l).W*Real.sqrt (terms l).card <
      ↑(4*l^8*(l-1):ℕ) := by
  have g : 2601*(c:ℝ)^2 < l := by exact_mod_cast large
  have z : (2:ℝ) ≤ l := by exact_mod_cast hl
  have n : Fintype.card (V l) ≤ 17*l^5 := by
    rw [vertices]
    have := Nat.pow_le_pow_left hl 5
    omega
  have k : (graph l).W = 2*l := rfl
  rw [k,terminals]
  have mult : (l:ℝ) ≤ 2*↑(l-1:ℕ) := by exact_mod_cast (show l ≤ 2*(l-1) by omega)
  have x : (c:ℝ)*Real.sqrt (↑(8*l^5:ℕ):ℝ) < (l:ℝ)^3/17 := by
    have y : (c:ℝ)^2 * (8*l^5:ℝ) < ((l:ℝ)^3/17)^2 := by
      have q := mul_lt_mul_of_pos_right g (show 0 < (l:ℝ)^5 by positivity)
      nlinarith [show 0 ≤ (c:ℝ)^2*l^5 by positivity]
    have r : ((c:ℝ)*Real.sqrt (↑(8*l^5:ℕ):ℝ))^2 < ((l:ℝ)^3/17)^2 := by
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      push_cast
      exact y
    nlinarith [show 0 ≤ (l:ℝ)^3/17 by positivity]
  calc
    _ ≤ (c:ℝ)*↑(17*l^5:ℕ)*↑(2*l:ℕ)*Real.sqrt (↑(8*l^5:ℕ):ℝ) := by gcongr
    _ = (c*Real.sqrt (↑(8*l^5:ℕ):ℝ))*(34*l^6) := by push_cast; ring
    _ < ((l:ℝ)^3/17)*(34*l^6) := mul_lt_mul_of_pos_right x (by positivity)
    _ = 2*(l:ℝ)^8*l := by ring
    _ ≤ _ := by
      push_cast
      convert mul_le_mul_of_nonneg_left mult (show (0:ℝ) ≤ 2*l^8 by positivity) using 1
      ring

end
end Layer

