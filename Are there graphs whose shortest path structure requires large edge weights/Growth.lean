import Boundary
noncomputable section
set_option autoImplicit false
namespace BBW.Grid
variable {L : ℕ} {i k : Ix L} {α β : ℝ} {h : Weight (V L)}

def rim (h : Weight (V L)) (i : Ix L) := row h i i.val + column h i i.val

/-- The outer corner dominates the inner one. -/
theorem corner (hp : Positive E h) (ha : 1 < α) (hb : 1 < β)
    (pres : TwoSided E (g α) h β α) (e : i.val = k.val+1) :
    β * (h (i,k) (k,k) + h (k,k) (k,i)) < h (i,k) (i,i) + h (i,i) (k,i) := by
  have lt : k.val < i.val := by omega
  have c := compare hp ha hb pres lt lt
  rw [col_step h k e,row_step h k e,row_step h i e,col_step h i e] at c
  linarith

/-- Equations (1) and (2), when added, give (3). -/
theorem strips (hp : Positive E h) (ha : 1 < α) (hb : 1 < β)
    (pres : TwoSided E (g α) h β α) (e : i.val = k.val+1) (nz : 0 < k.val) :
    β * row h k k.val < row h i k.val + h (i,k) (k,k) ∧
    β * column h k k.val < column h i k.val + h (k,k) (k,i) := by
  have lt : k.val < i.val := by omega
  have z : (0 : Ix L).val < k.val := nz
  have x := compare hp ha hb pres lt z
  have y := compare hp ha hb pres z lt
  have h1 := hp (show E (i,0) (k,0) from Or.inl ⟨e,rfl⟩)
  have h2 := hp (show E (0,k) (0,i) from Or.inr ⟨rfl,e⟩)
  have b : 0 < β := by linarith
  rw [col_step h 0 e,col_step h k e] at x
  rw [row_step h 0 e,row_step h k e] at y
  simp only [Fin.val_zero,row,column] at x y
  constructor
  · linarith [mul_pos b h1]
  · linarith [mul_pos b h2]

/-- Equation (3) on PDF page 18. The extra two edges are the inward corner. -/
theorem equation3 (hp : Positive E h) (ha : 1 < α) (hb : 1 < β)
    (pres : TwoSided E (g α) h β α) (e : i.val = k.val+1) (nz : 0 < k.val) :
    β * (row h k k.val + column h k k.val) <
      row h i k.val + column h i k.val + h (i,k) (k,k) + h (k,k) (k,i) := by
  obtain ⟨x,y⟩ := strips hp ha hb pres e nz
  rw [mul_add]
  linarith only [add_lt_add x y]

theorem grow (hp : Positive E h) (ha : 1 < α) (hb : 1 < β)
    (pres : TwoSided E (g α) h β α) (e : i.val = k.val+1) (nz : 0 < k.val) :
    β * rim h k < rim h i := by
  have xy := equation3 hp ha hb pres e nz
  have c := corner hp ha hb pres e
  have h1 := hp (show E (i,k) (k,k) from Or.inl ⟨e,rfl⟩)
  have h2 := hp (show E (k,k) (k,i) from Or.inr ⟨rfl,e⟩)
  have hc := mul_lt_mul_of_pos_right hb (add_pos h1 h2)
  unfold rim
  rw [row_step h i e,col_step h i e]
  linarith

/-- Induct inside a single ambient grid, retaining a common lower bound. -/
theorem rim_lower (hp : Positive E h) (ha : 1 < α) (hb : 1 < β)
    (pres : TwoSided E (g α) h β α) {m : ℝ} (lo : Least E h m)
    (i : Ix L) (hi : 0 < i.val) :
    β^i.val * m ≤ rim h i := by
  obtain ⟨a,b,f,rfl⟩ := lo.1
  have bp : 0 < β := by linarith
  have aux (n : ℕ) (hn : n+1 ≤ L) :
      β^(n+1)*h a b ≤ rim h (⟨n+1,by omega⟩ : Ix L) := by
    induction n with
    | zero =>
      let j : Ix L := ⟨1,by omega⟩
      have e : j.val = (0 : Ix L).val+1 := rfl
      have hc := corner hp ha hb pres e
      have hl := lo.2 (show E (j,0) (0,0) from Or.inl ⟨e,rfl⟩)
      have hr := hp (show E (0,0) (0,j) from Or.inr ⟨rfl,e⟩)
      change β^1*h a b ≤ rim h j
      unfold rim
      rw [row_step h j e,col_step h j e,pow_one]
      simp only [Fin.val_zero,row,column]
      linarith [mul_le_mul_of_nonneg_left hl bp.le,mul_pos bp hr]
    | succ n ih =>
      have ht := ih (by omega)
      have e : (⟨n+1+1,by omega⟩ : Ix L).val = (⟨n+1,by omega⟩ : Ix L).val+1 := rfl
      have step := grow hp ha hb pres e (Nat.succ_pos _)
      rw [pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left ht bp.le).trans step.le
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  have eq : i = (⟨n+1,by omega⟩ : Ix L) := Fin.ext hn
  rw [eq]
  exact aux n (by omega)

theorem lemma53 (hp : Positive E h) (ha : 1 < α) (hb : 1 < β)
    (pres : TwoSided E (g α) h β α) (lo : Least E h 1) (hL : 0 < L) :
    β^L ≤ rim h (Fin.last L) := by
  simpa using rim_lower hp ha hb pres lo (Fin.last L) hL

theorem rim_upper {M : ℝ} (mx : Greatest E h M) (i : Ix L) :
    rim h i ≤ 2*(i.val:ℝ)*M := by
  have aux (n : ℕ) (hn : n ≤ L) :
      row h i n + column h i n ≤ 2*(n:ℝ)*M := by
    induction n with
    | zero => simp [row,column]
    | succ n ih =>
      have he : (atIx L (n+1)).val = (atIx L n).val + 1 := by
        simp [atIx, min_eq_left hn,min_eq_left (show n ≤ L by omega)]
      have a := mx.2 (show E (i,atIx L n) (i,atIx L (n+1)) from Or.inr ⟨rfl,he⟩)
      have b := mx.2 (show E (atIx L (n+1),i) (atIx L n,i) from Or.inl ⟨he,rfl⟩)
      rw [row,column,Nat.cast_succ]
      linarith [ih (by omega)]
  exact aux i.val (Nat.le_of_lt_succ i.isLt)

theorem finite_grid (ha : 1 < α) (hb : 1 < β) (hL : 0 < L)
    (hp : Positive E h) (pres : TwoSided E (g α) h β α) :
    ∃ r, Aspect E h r ∧ β^L ≤ 2*(L:ℝ)*r := by
  let j : Ix L := ⟨1,by omega⟩
  have e : E (j,0) (0,0) := Or.inl ⟨rfl,rfl⟩
  obtain ⟨⟨m,lo⟩,⟨M,mx⟩⟩ := extrema ⟨_,_,e⟩ h
  refine ⟨M/m,⟨hp,m,M,lo,mx,rfl⟩,?_⟩
  have hm := (rim_lower hp ha hb pres lo (Fin.last L) hL).trans (rim_upper mx (Fin.last L))
  obtain ⟨u,v,he,rfl⟩ := lo.1
  rw [← mul_div_assoc]
  exact (le_div_iff₀ (hp he)).mpr hm

end BBW.Grid
