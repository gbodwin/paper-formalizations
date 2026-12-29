import Directed.Meter
namespace Directed.Cost
open Program Witness Finset
variable {V J : Type} [Fintype V] [LinearOrder V] [Fintype J] [LinearOrder J]
    {P R S : ℕ} {x y : ℚ}

/-- Exact unsigned numerator bound for a common denominator P. -/
def Grid (P R : ℕ) (x : ℚ) := ∃ a : ℕ, a ≤ R ∧ x*P = a
theorem Grid.zero (P R) : Grid P R 0 := ⟨0,Nat.zero_le _,by simp⟩
theorem Grid.one (P) : Grid P P 1 := ⟨P,le_rfl,by simp⟩
theorem Grid.weaken (hx : Grid P R x) (he : R ≤ S) : Grid P S x :=
  let ⟨a,ha,h⟩ := hx; ⟨a,ha.trans he,h⟩
theorem Grid.add (hx : Grid P R x) (hy : Grid P S y) : Grid P (R+S) (x+y) := by
  obtain ⟨a,ha,h⟩ := hx
  obtain ⟨b,hb,h'⟩ := hy
  exact ⟨a+b,Nat.add_le_add ha hb,by rw [add_mul,h,h',Nat.cast_add]⟩
theorem Grid.four (hx : Grid P R x) : Grid P (4*R) (4*x) := by
  obtain ⟨a,ha,h⟩ := hx
  exact ⟨4*a,Nat.mul_le_mul_left _ ha,by rw [mul_assoc,h]; push_cast; rfl⟩
theorem Grid.pospart (hx : Grid P R x) (hy : Grid P S y) :
    Grid P R (max 0 (x-y)) := by
  rcases le_total x y with h | h
  · rw [max_eq_left (sub_nonpos.mpr h)]
    exact .zero _ _
  obtain ⟨a,ha,e⟩ := hx
  obtain ⟨b,_,f⟩ := hy
  have t : b ≤ a := by
    exact Nat.cast_le (α := ℚ) |>.mp (by rw [← e,← f]; gcongr)
  exact ⟨a-b,by omega,by rw [max_eq_right (sub_nonneg.mpr h),sub_mul,e,f,Nat.cast_sub t]⟩

theorem Grid.sum {X : Type} (A : Finset X) {f : X → ℚ} (hf : ∀ x, Grid P R (f x)) :
    Grid P (A.card*R) (∑ x ∈ A, f x) := by
  choose u hu he using hf
  exact ⟨∑ x ∈ A, u x,by simpa using sum_le_sum (s := A) (fun x _ => hu x),
    by rw [sum_mul,Nat.cast_sum]; exact sum_congr rfl (fun x _ => he x)⟩

omit [LinearOrder V] [Fintype V] in
theorem path_grid {u : V → ℚ} (hu : ∀ x, Grid P R (u x)) (l : List V) :
    Grid P (l.length * R) (len u l) := by
  induction l with
  | nil => simp [len,Grid.zero]
  | cons x l ih =>
    rw [List.length_cons,Nat.succ_mul,add_comm]
    exact (hu x).add ih

theorem label_grid (G : V → V → Prop) [DecidableRel G] {u : V → ℚ}
    (hu : ∀ x, Grid P R (u x)) (a b : V) : Grid P P (metric G u a b) := by
  unfold metric
  split
  · exact Grid.one _
  rename_i l e
  rcases le_total 1 (len u l) with h | h
  · rw [min_eq_left h]; exact Grid.one _
  rw [min_eq_right h]
  obtain ⟨z,_,ez⟩ := path_grid hu l
  exact ⟨z,Nat.cast_le (α := ℚ) |>.mp (by rw [← ez]; exact mul_le_of_le_one_left (by positivity) h),ez⟩

omit [LinearOrder J] [LinearOrder V] in
theorem mass_grid (U : Finset V) {w : J → V → ℚ} (hw : ∀ j x, Grid P R (w j x)) :
    Grid P (Fintype.card J*(Fintype.card V*R)) (mass U w) := by
  exact (Grid.sum univ (fun j => Grid.sum U (hw j))).weaken (by rw [card_univ]; gcongr; exact card_le_univ _)

omit [LinearOrder J] [LinearOrder V] [Fintype V] in
theorem value_grid {d : J → V → ℚ} (hd : ∀ j x, Grid P P (d j x)) (x y : V) :
    Grid P (Fintype.card J*P) (value d x y) := by
  simpa only [value,gain,card_univ] using Grid.sum univ (fun j => (hd j y).pospart (hd j x))
end Directed.Cost
