import LightEFTSpanners.CorrectedBudgetSeed

/-! Strict homogeneous feasibility. Integer perceptron with a finite
trail of violations. Reconstruct the iterate by summing over the trail.
The norm bound and the frequency of a violated row give a thin direction
for every feasible point at once. -/
namespace LightEFTSpanners.StrictLP
open Finset
variable {I J : Type} [Fintype J] [LinearOrder J]

def liftQ (x : I → ℤ) : I → ℚ := fun i => x i

@[simp] theorem lift_zero : liftQ (0 : I → ℤ) = 0 := by ext; simp [liftQ]
@[simp] theorem lift_add (x y : I → ℤ) : liftQ (x+y) = liftQ x + liftQ y := by
  ext; simp [liftQ]
@[simp] theorem lift_sub (x y : I → ℤ) : liftQ (x-y) = liftQ x - liftQ y := by
  ext; simp [liftQ]
@[simp] theorem lift_mul (c : ℤ) (x : I → ℤ) : liftQ (c • x) = (c:ℚ) • liftQ x := by
  ext; simp [liftQ]

variable [Fintype I]

theorem lift_dot (x y : I → ℤ) : liftQ x ⬝ᵥ liftQ y = ((x ⬝ᵥ y : ℤ):ℚ) := by
  simp [dotProduct,liftQ]

def sq (x : I → ℚ) : ℚ := x ⬝ᵥ x

theorem sq_eq (x : I → ℚ) : sq x = ∑ i, x i ^ 2 := by simp [sq,dotProduct,pow_two]
theorem sq_ge (x : I → ℚ) : 0 ≤ sq x := by rw [sq_eq]; exact sum_nonneg fun _ _ => sq_nonneg _
theorem part_sq (x : I → ℚ) (i : I) : x i ^ 2 ≤ sq x := by
  rw [sq_eq]; exact single_le_sum (f:=fun j => x j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)

theorem sq_le {x : I → ℚ} {u : ℚ} (h : ∀ i, |x i| ≤ u) : sq x ≤ Fintype.card I * u^2 := by
  rw [sq_eq]
  simpa using (sum_le_sum (s:=univ) fun i _ => sq_le_sq.mpr ((h i).trans (le_abs_self _)))

theorem cauchy (x y : I → ℚ) : (x ⬝ᵥ y)^2 ≤ sq x * sq y := by
  rw [sq_eq,sq_eq]; exact sum_mul_sq_le_sq_mul_sq univ x y

def Strict (w : J → I → ℤ) (z : I → ℚ) := ∀ j, 0 < liftQ (w j) ⬝ᵥ z

def position (w : J → I → ℤ) (t : List J) : I → ℤ := (t.map w).sum

def bad (w : J → I → ℤ) (t : List J) : Finset J :=
  univ.filter fun j => w j ⬝ᵥ position w t ≤ 0

def extend (w : J → I → ℤ) (t : List J) : List J :=
  if h : (bad w t).Nonempty then (bad w t).min' h :: t else t

def trail (w : J → I → ℤ) : ℕ → List J := Nat.rec [] (fun _ => extend w)

variable {w : J → I → ℤ} {t : List J} {N : ℕ} {u : ℚ}

omit [LinearOrder J] in
theorem done_strict (h : ¬(bad w t).Nonempty) : Strict w (liftQ (position w t)) := by
  intro j
  rw [lift_dot,Int.cast_pos]
  exact lt_of_not_ge fun hn => h ⟨j,mem_filter.mpr ⟨mem_univ _,hn⟩⟩

omit [LinearOrder J] [Fintype J] [Fintype I] in
theorem position_cons (j : J) (w : J → I → ℤ) (t : List J) :
    position w (j::t) = w j + position w t := by simp [position]

theorem length_le (w : J → I → ℤ) (N : ℕ) : (trail w N).length ≤ N := by
  induction N with
  | zero => exact le_rfl
  | succ n ih =>
    change (extend w (trail w n)).length ≤ _
    unfold extend
    split
    · rw [List.length_cons]; omega
    · omega

theorem failed_length (h : (bad w (trail w N)).Nonempty) : (trail w N).length = N := by
  induction N with
  | zero => rfl
  | succ n ih =>
    change (bad w (extend w (trail w n))).Nonempty at h
    change (extend w (trail w n)).length = _
    unfold extend at *
    split
    · rename_i hn; rw [List.length_cons,ih hn]
    · rename_i hn; rw [dite_eq_right hn] at h; contradiction

theorem trail_bound (hb : ∀ j, sq (liftQ (w j)) ≤ u) (hu : 0 ≤ u) (N : ℕ) :
    sq (liftQ (position w (trail w N))) ≤ N*u := by
  induction N with
  | zero => simp [trail,position,sq]
  | succ n ih =>
    change sq (liftQ (position w (extend w (trail w n)))) ≤ _
    unfold extend
    split
    · rename_i h
      let j := (bad w (trail w n)).min' h
      have hm : j ∈ bad w (trail w n) := min'_mem _ _
      have hn : liftQ (w j) ⬝ᵥ liftQ (position w (trail w n)) ≤ 0 := by
        rw [lift_dot,Int.cast_nonpos]; exact (mem_filter.mp hm).2
      rw [position_cons,lift_add,Nat.cast_succ]
      change sq (liftQ (w j) + _) ≤ _
      unfold sq at *
      rw [add_dotProduct,dotProduct_add,dotProduct_add,
        dotProduct_comm (liftQ (position w (trail w n))) (liftQ (w j))]
      linarith [hb j]
    · rw [Nat.cast_succ]; linarith

theorem total_count (t : List J) : ∑ j, t.count j = t.length := by
  induction t with
  | nil => simp
  | cons a t ih =>
    simp only [List.count_cons,beq_iff_eq,sum_add_distrib,ih,List.length_cons]
    simp

theorem popular (t : List J) [Nonempty J] :
    (univ.filter fun j => t.length ≤ Fintype.card J * t.count j).Nonempty := by
  by_contra h
  have hn (j : J) : Fintype.card J * t.count j < t.length :=
    lt_of_not_ge fun ha => h ⟨j,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  have hh := sum_lt_sum_of_nonempty (s:=univ) univ_nonempty (fun i _ => hn i)
  rw [← mul_sum,total_count,sum_const,smul_eq_mul,card_univ] at hh
  exact (lt_irrefl _ hh)

def common [Nonempty J] (t : List J) : J :=
  (univ.filter fun j => t.length ≤ Fintype.card J * t.count j).min' (popular t)

theorem common_spec [Nonempty J] (t : List J) :
    t.length ≤ Fintype.card J * t.count (common t) :=
  (mem_filter.mp (min'_mem _ (popular t))).2

omit [Fintype J] in
theorem projection {z : I → ℚ} (hz : Strict w z) (j : J) (t : List J) :
    t.count j * (liftQ (w j) ⬝ᵥ z) ≤ liftQ (position w t) ⬝ᵥ z := by
  induction t with
  | nil => simp [position]
  | cons i t ih =>
    rw [position_cons,lift_add,add_dotProduct,List.count_cons]
    by_cases he : i = j
    · subst i; simp; linarith
    · simp [he]; linarith [hz i]


theorem shrink_arith {M r p y c u z : ℚ} (hm : 0 < M) (hr : 0 < r)
    (hp : 0 < p) (hf : (M*r)^2 ≤ r*c) (hs : c*p ≤ y)
    (hy : y^2 ≤ (M*r)^2*u*z) : (M*p)^2 ≤ u*z := by
  have ha : M^2*r ≤ c := by
    apply le_of_mul_le_mul_left _ hr
    linear_combination hf
  have hh : M^2*r*p ≤ y := (mul_le_mul_of_nonneg_right ha hp.le).trans hs
  apply le_of_mul_le_mul_left _ (show 0 < (M*r)^2 by positivity)
  calc
    _ = (M^2*r*p)^2 := by ring
    _ ≤ y^2 := pow_le_pow_left₀ (by positivity) hh _
    _ ≤ _ := by rw [← mul_assoc]; exact hy

def rounds (J : Type) [Fintype J] (M : ℕ) := (M * Fintype.card J)^2

theorem thin [Nonempty J] {M : ℕ} (hm : 0 < M) (hb : ∀ j, sq (liftQ (w j)) ≤ u)
    (hu : 0 ≤ u) (h : (bad w (trail w (rounds J M))).Nonempty)
    {z : I → ℚ} (hz : Strict w z) :
    (M * (liftQ (w (common (trail w (rounds J M)))) ⬝ᵥ z))^2 ≤ u * sq z := by
  let t := trail w (rounds J M)
  let y := liftQ (position w t)
  have hh := common_spec t
  have hl : t.length = (M*Fintype.card J)^2 := failed_length h
  rw [hl] at hh
  refine shrink_arith (r:=(Fintype.card J:ℚ)) (by positivity) (by positivity) (hz _)
    ?_ (projection hz (common t) t) ?_
  · exact_mod_cast hh
  · have hsq : sq y ≤ (M * (Fintype.card J:ℚ))^2*u := by
      simpa only [y,t,rounds,Nat.cast_pow,Nat.cast_mul] using trail_bound hb hu (rounds J M)
    exact (cauchy y z).trans (mul_le_mul_of_nonneg_right hsq (sq_ge _))

end LightEFTSpanners.StrictLP
