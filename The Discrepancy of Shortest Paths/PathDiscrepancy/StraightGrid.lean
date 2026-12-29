import PathDiscrepancy.SquareRows

namespace PathDiscrepancy.Square
open PointLine
noncomputable def see (p : Site) : ℝ × ℝ := (p.1,p.2)
def normal (d : Site) := 0 < d.1 ∧ 0 < d.2 ∧ Nat.Coprime d.1 d.2

noncomputable def slope (d : Site) (s : Bool) : ℝ :=
  if s then -((d.2:ℝ)/d.1) else (d.2:ℝ)/d.1
noncomputable def bias (N : ℕ) (d : Site) (s : Bool) (k : ℤ) : ℝ :=
  if s then ((N-1:ℕ):ℝ) - k/d.1 else (k:ℝ)/d.1
noncomputable def straight (N : ℕ) (l : Tag) : Line ℝ :=
  .inr (slope l.1 l.2.1,bias N l.1 l.2.1 l.2.2)

theorem see_inj : Function.Injective see := by
  intro x y h
  simp only [see,Prod.mk.injEq,Nat.cast_inj] at h
  exact Prod.ext h.1 h.2

theorem primitive_eq {a b c d : ℕ} (pa : 0 < a) (_pc : 0 < c)
    (e : Nat.Coprime a b) (f : Nat.Coprime c d) (eq : b*c = d*a) : a = c ∧ b = d := by
  have i : a ∣ c := e.dvd_of_dvd_mul_left (by rw [eq]; exact dvd_mul_left _ _)
  have j : c ∣ a := f.dvd_of_dvd_mul_left (by rw [← eq]; exact dvd_mul_left _ _)
  have h := Nat.dvd_antisymm i j
  subst c
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_right pa eq⟩

theorem slope_inj {d e : Site} {s t : Bool} (a : normal d) (b : normal e)
    (eq : slope d s = slope e t) : d = e ∧ s = t := by
  have da : 0 < (d.1:ℝ) := Nat.cast_pos.mpr a.1
  have db : 0 < (e.1:ℝ) := Nat.cast_pos.mpr b.1
  have x := div_pos (Nat.cast_pos.mpr a.2.1) da
  have y := div_pos (Nat.cast_pos.mpr b.2.1) db
  have i : (d.2:ℝ)/d.1 = (e.2:ℝ)/e.1 ∧ s = t := by
    cases s <;> cases t <;> simp [slope] at eq ⊢ <;> linarith
  have h := (div_eq_div_iff da.ne' db.ne').mp i.1
  have z := primitive_eq a.1 b.1 a.2.2 b.2.2 (by exact_mod_cast h)
  exact ⟨Prod.ext z.1 z.2,i.2⟩

theorem straight_inj {N : ℕ} {l j : Tag} (a : normal l.1) (b : normal j.1)
    (eq : straight N l = straight N j) : l = j := by
  rcases l with ⟨d,s,c⟩
  rcases j with ⟨e,t,k⟩
  change normal d at a
  change normal e at b
  simp only [straight,Sum.inr.injEq,Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl⟩ := slope_inj a b eq.1
  have nz : (d.1:ℝ) ≠ 0 := (Nat.cast_pos.mpr a.1).ne'
  have h : (c:ℝ)/d.1 = (k:ℝ)/d.1 := by cases s <;> simpa [bias] using eq.2
  have z : c = k := Int.cast_injective ((div_eq_div_iff nz nz).mp h |> mul_right_cancel₀ nz)
  rw [z]

theorem incident {N : ℕ} {p : Site} {l : Tag} (a : normal l.1) (m : p ∈ sites N) :
    p ∈ row N l ↔ onLine (see p) (straight N l) := by
  rcases l with ⟨d,s,k⟩
  have nz : (d.1:ℝ) ≠ 0 := (Nat.cast_pos.mpr a.1).ne'
  have le : p.2 ≤ N-1 := Nat.le_sub_one_of_lt (coords.mp m).2
  rw [in_row,and_iff_right m,← Int.cast_inj (α := ℝ)]
  cases s <;> simp only [mark,flip,see,straight,slope,bias,onLine,
    Bool.false_eq_true,↓reduceIte,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
  · rw [div_mul_eq_mul_div,← add_div,eq_div_iff nz]
    constructor <;> intro h <;> linarith
  rw [Nat.cast_sub le,neg_mul,div_mul_eq_mul_div]
  constructor
  · intro h
    apply (mul_right_cancel₀ nz)
    rw [add_mul,sub_mul,neg_mul,div_mul_cancel₀ _ nz,div_mul_cancel₀ _ nz]
    linarith
  intro h
  have z := congrArg (· * (d.1:ℝ)) h
  rw [add_mul,sub_mul,neg_mul,div_mul_cancel₀ _ nz,div_mul_cancel₀ _ nz] at z
  linarith

end PathDiscrepancy.Square
