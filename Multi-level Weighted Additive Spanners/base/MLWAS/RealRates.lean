import MLWAS.Profile
namespace MLWAS.Continuous.Pack
open Finset
noncomputable section
open scoped Classical
open Repair (bits hubBits)
variable {V : Type} {G : Continuous.Graph V} {H F K : Edges V} {x y z : V}
  {S : Finset V} {d t i j : ℝ} {a b k c N : ℕ} {D : Trip G}

variable [Fintype V] {T : ℕ → Finset V} {R f : ℕ → Edges V} {L : ℕ}

def total (G : Graph V) (T : ℕ → Finset V) (L : ℕ) (R : ℕ → Edges V) :=
  ∑ i ∈ range L, price V (count G T i) (R i).card

def output (G : Graph V) (T : ℕ → Finset V) (L : ℕ) (f : ℕ → Edges V) :=
  rounding L fun i => choose G (T i) (f i)

def traces (G : Graph V) (T : ℕ → Finset V) (L : ℕ) (f : ℕ → Edges V) :=
  ∀ i < L, Cube.Result G (Cube.tunedSize V) (T i) (f i)

theorem profile (nested : Antitone T) (o : traces G T L f) :
    Feasible (network G T nested) L (output G T L f) ∧
    ∀ R, Feasible (network G T nested) L R →
      (cost L (output G T L f):ℝ) ≤ 4*logCost G*total G T L R := by
  refine ⟨round_valid (fun i h => (local_bound (o i h)).1),?_⟩
  intro R ok
  let q := fun i => if i < L then price V (count G T i) (R i).card else 0
  have pos : ∀ i, 0 ≤ q i := by
    intro i; unfold q price; split <;> positivity
  have dec : Antitone q := by
    intro i j h
    by_cases a : j < L
    · simp only [q,ite_eq_left a,ite_eq_left (h.trans_lt a)]
      exact price_mono _ (antitone_count G nested h) (card_le_card (ok.2 i j h a))
    · simpa [q,a] using pos i
  have eq : ∑ i ∈ range L, q i = total G T L R :=
    sum_congr rfl fun _ h => ite_eq_left (mem_range.mp h)
  have b := weighted dec pos L
  rw [eq] at b
  unfold output rounding
  apply (Nat.cast_le (α:=ℝ) |>.mpr (propagate_cost ..)).trans
  rw [show (4:ℝ)*logCost G*total G T L R = logCost G*(4*total G T L R) by ring]
  apply le_trans _ (mul_le_mul_of_nonneg_left b (by positivity))
  rw [Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro k hk
  have i := inside_round (mem_range.mp hk)
  simp only [Function.comp_apply,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,q,ite_eq_left i]
  rw [mul_left_comm (logCost G:ℝ)]
  exact mul_le_mul_of_nonneg_left ((local_bound (o _ i)).2 _ (ok.1 _ i)) (by positivity)

def massAt (n s a : ℕ) : ℝ :=
  if (a:ℝ)*Real.sqrt s ≤ n then 0 else Real.sqrt a

def tailMass (G : Graph V) (T : ℕ → Finset V) (L : ℕ) :=
  ∑ i ∈ range L, massAt (Fintype.card V) (T 0).card (count G T i)

def incidence (G : Graph V) (T : ℕ → Finset V) (L : ℕ) :=
  ∑ i ∈ range L, (count G T i:ℝ)

def Dense (G : Graph V) (T : ℕ → Finset V) (L : ℕ) (A : ℝ) :=
  tailMass G T L * Real.sqrt (T 0).card ≤ A * incidence G T L

theorem term (V : Type) [Fintype V] (s a b : ℕ) :
    price V a b * Real.sqrt s ≤
      Fintype.card V * ((b:ℝ) + massAt (Fintype.card V) s a * Real.sqrt s) := by
  unfold price massAt
  dsimp only
  split
  next h =>
    rw [zero_mul,add_zero]
    apply le_trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
      (Real.sqrt_nonneg _))
    convert mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) b) using 1; ring
  next =>
    apply le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _))
    rw [mul_assoc]
    gcongr
    exact le_add_of_nonneg_left (by positivity)

theorem total_rate {A : ℝ} (nested : Antitone T) (ok : Feasible (network G T nested) L R)
    (pos : 0 ≤ A) (dense : Dense G T L A) :
    total G T L R * Real.sqrt (T 0).card ≤ (1+2*A)*Fintype.card V*cost L R := by
  have inc : incidence G T L ≤ 2*(cost L R:ℝ) := by
    unfold incidence cost
    rw [Nat.cast_sum,mul_sum]
    exact sum_le_sum fun i hi => by exact_mod_cast active_lower (G:=G) (S:=T i) (ok.1 i (mem_range.mp hi))
  have h : total G T L R * Real.sqrt (T 0).card ≤
      Fintype.card V * ((cost L R:ℝ) + tailMass G T L * Real.sqrt (T 0).card) := by
    unfold total cost tailMass
    rw [sum_mul,Nat.cast_sum,sum_mul,← sum_add_distrib,mul_sum]
    exact sum_le_sum fun i _ => term V _ _ _
  apply h.trans
  have u := dense.trans (mul_le_mul_of_nonneg_left inc pos)
  apply (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) u)
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))).trans
  exact le_of_eq (by ring)

theorem density_test {A : ℝ} (pos : 0 ≤ A)
    (cond : ∀ i < L, (count G T i:ℝ)*Real.sqrt (T 0).card ≤ Fintype.card V ∨
      ((T 0).card:ℝ) ≤ A^2*count G T i) : Dense G T L A := by
  unfold Dense tailMass incidence
  rw [sum_mul,mul_sum]
  apply sum_le_sum
  intro i hi
  specialize cond i (mem_range.mp hi)
  unfold massAt
  split
  · rw [zero_mul]; positivity
  next h =>
    rw [← Real.sqrt_mul (by positivity),Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    convert mul_le_mul_of_nonneg_left (cond.resolve_left h)
      (Nat.cast_nonneg (α:=ℝ) (count G T i)) using 1; ring

end
end MLWAS.Continuous.Pack

