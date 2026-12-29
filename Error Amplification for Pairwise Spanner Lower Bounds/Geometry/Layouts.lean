import Geometry.Near
open SimpleGraph Finset Final
open scoped Classical
namespace Geometry
noncomputable section
variable {q r k F J : ℕ}

def encode (n x y : ℕ) := x*n+y
lemma code_lt {m n x y : ℕ} (hx : x < m) (hy : y < n) : encode n x y < m*n := by
  have t := Nat.mul_le_mul_right n hx
  rw [Nat.succ_mul] at t
  unfold encode; omega

lemma code_inj {n x y u v : ℕ} (hy : y < n) (hv : v < n)
    (eq : encode n x y = encode n u v) : x = u ∧ y = v := by
  have h : x = u := by
    rcases lt_trichotomy x u with l|e|l
    · have t := code_lt l hy
      unfold encode at *
      omega
    · exact e
    · have t := code_lt l hv
      unfold encode at *
      omega
  subst u
  exact ⟨rfl,Nat.add_left_cancel eq⟩

def digit (v : Key r k) := encode k v.1.val v.2.val
lemma digit_lt (v : Key r k) : digit v < r*k := code_lt v.1.isLt v.2.isLt
lemma digit_inj (x y : Key r k) (h : digit x = digit y) : x = y := by
  obtain ⟨hx,hy⟩ := code_inj x.2.isLt y.2.isLt (x := x.1.val) (u := y.1.val) h
  exact Prod.ext (Fin.ext hx) (Fin.ext hy)
lemma digit_diff (x y : Key r k) (h : x.1 = y.1) : |(digit x : ℤ) - digit y| ≤ (k : ℤ) := by
  unfold digit encode; rw [h,abs_le]; push_cast; omega

def serial (t : Key r k × Key r k) := encode (r*k) (digit t.1) (digit t.2)
lemma serial_lt (t : Key r k × Key r k) : serial t < (r*k)^2 := by
  rw [sq]; exact code_lt (digit_lt _) (digit_lt _)

lemma serial_diff (t u : Key r k × Key r k) (h : t.1.1 = u.1.1) :
    |(serial t : ℤ) - serial u| ≤ ((k*(r*k) : ℕ) : ℤ) := by
  have bound (v : Key r k × Key r k) :
      serial v < v.1.1.val*k*(r*k) + k*(r*k) ∧
      v.1.1.val*k*(r*k) ≤ serial v := by
    have tt := digit_lt v.2
    have lt := code_lt (show digit v.1 < v.1.1.val*k+k by
      unfold digit encode; omega) tt
    unfold serial
    rw [Nat.add_mul] at lt
    exact ⟨lt,Nat.le_trans (Nat.mul_le_mul_right _
      (show v.1.1.val*k ≤ digit v.1 from Nat.le_add_right ..)) (Nat.le_add_right ..)⟩
  have x := bound t
  have y := bound u
  rw [h] at x
  rw [abs_le]
  omega

def plane (pq : 0 < q) (pf : 0 < F) (pj : 0 < J) (width : (r*k)^2 = F*q)
    (bucket : k*(r*k) = J*q) : Chart (Fin q) q r k F J 1 where
  qp := pq
  fp := pf
  jp := pj
  yp := Nat.mul_pos pf pq
  a d := d.val
  b _ := 0
  x t := serial t
  y _ := 0
  ab := by intro d; simp; omega
  xy := by
    intro t
    have h := (serial_lt t).trans_eq width
    refine ⟨by omega,?_,by omega,by omega⟩
    exact_mod_cast h
  di := by intro d e h _; exact Fin.ext (by omega)
  ti := by
    intro t u h _
    have eq : serial t = serial u := by exact_mod_cast h
    obtain ⟨e,f⟩ := code_inj (digit_lt t.2) (digit_lt u.2) (x := digit t.1) (u := digit u.1) eq
    exact Prod.ext (digit_inj _ _ e) (digit_inj _ _ f)
  coarse := by
    intro t u h _
    have eq := serial_diff t u h
    rw [bucket,Nat.cast_mul] at eq
    exact ⟨eq,by simp; positivity⟩

def space (pq : 0 < q) (pf : 0 < F) (pj : 0 < J) (width : r*k = F*q)
    (bucket : k = J*q) : Chart (Fin q × Fin q) q r k F J (F*q) where
  qp := pq
  fp := pf
  jp := pj
  yp := le_rfl
  a d := d.1.val
  b d := d.2.val
  x t := digit t.1
  y t := digit t.2
  ab := by
    intro d
    refine ⟨by omega,by omega,by omega,by omega,?_⟩
    exact_mod_cast Nat.mul_lt_mul_of_pos_left d.2.isLt pf
  xy := by
    intro t
    refine ⟨by omega,?_,by omega,?_⟩
    · exact_mod_cast (digit_lt t.1).trans_eq width
    · exact_mod_cast (digit_lt t.2).trans_eq width
  di := by intro d e h i; exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  ti := by
    intro t u h i
    exact Prod.ext (digit_inj _ _ (by exact_mod_cast h)) (digit_inj _ _ (by exact_mod_cast i))
  coarse := by
    intro t u h i
    have eq : (k : ℤ) = (J : ℤ)*q := by exact_mod_cast bucket
    rw [← eq]
    exact ⟨digit_diff _ _ h,digit_diff _ _ i⟩
end
end Geometry
