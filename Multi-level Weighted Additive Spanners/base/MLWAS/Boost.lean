import MLWAS.Five
namespace MLWAS.Repair
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : Graph V} {H F K : Edges V} {x y z : V}
  {S : Finset V} {d t i j a b k c N : ℕ} {D : Trip G}

abbrev Weights (V : Type) := Sym2 V → ℕ
variable {w : Weights V} {g : ℕ}

def mass (G : Graph V) (w : Weights V) := ∑ e ∈ G.E, w e

def ticket (G : Graph V) (w : Weights V) : Fin (mass G w) ≃ (Σ e : ↥G.E, Fin (w e.val)) :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact sum_attach G.E w)).symm

def pick (G : Graph V) (w : Weights V) (i : Fin (mass G w)) := (ticket G w i).1.val

theorem pick_sum (G : Graph V) (w : Weights V) (f : Sym2 V → ℝ) :
    ∑ i, f (pick G w i) = ∑ e ∈ G.E, (w e:ℝ)*f e := by
  unfold pick
  rw [Equiv.sum_comp (ticket G w) (fun e => f e.1.val),Fintype.sum_sigma]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact sum_attach G.E (fun e => (w e:ℝ)*f e)

variable [Fintype V]

def units (H : Edges V) (D : Trip G) (e : Sym2 V) :=
  ∑ j ∈ range (levels G),
    if e ∈ cut G (labels H D (scale j)) then scale (levels G-j) else 0

def boost (w : Weights V) (H : Edges V) (D : Trip G) : Weights V :=
  fun e => w e * (scale (levels G) + units H D e)

theorem boost_eq (w : Weights V) (H : Edges V) (D : Trip G) (e : Sym2 V) :
    (boost w H D e:ℝ) = scale (levels G) * (w e:ℝ) * (1 + toll H D e) := by
  have a : (units H D e:ℝ) = (scale (levels G):ℝ) * toll H D e := by
    unfold units toll
    rw [Nat.cast_sum,mul_sum]
    refine sum_congr rfl fun j hj => ?_
    unfold band
    split
    · rw [← mul_div_assoc,mul_one,eq_div_iff (by unfold scale; positivity)]
      norm_cast
      unfold scale
      rw [← pow_add,Nat.sub_add_cancel (mem_range.mp hj).le]
    · simp
  unfold boost
  rw [Nat.cast_mul,Nat.cast_add,a]
  ring

theorem boost_pos (h : 0 < mass G w) (H : Edges V) (D : Trip G) :
    0 < mass G (boost w H D) := by
  apply h.trans_le
  apply sum_le_sum
  intro e _
  unfold boost
  exact Nat.le_mul_of_pos_right _ (by unfold scale; positivity)

def LowCost (w : Weights V) (g : ℕ) (H : Edges V) (D : Trip G) :=
  ((4*g:ℕ):ℝ) * ∑ i, toll H D (pick G w i) < mass G w

theorem mass_boost (cheap : LowCost w g H D) :
    ((4*g:ℕ):ℝ) * mass G (boost w H D) ≤
      (scale (levels G):ℝ) * ((4*g:ℕ)+1:ℝ) * mass G w := by
  unfold LowCost at cheap
  rw [pick_sum] at cheap
  have eq : (mass G (boost w H D):ℝ) = (scale (levels G):ℝ) *
      ((mass G w:ℝ) + ∑ e ∈ G.E, (w e:ℝ)*toll H D e) := by
    unfold mass
    rw [Nat.cast_sum,Nat.cast_sum,← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [boost_eq]
    ring
  rw [eq]
  linarith only [mul_le_mul_of_nonneg_left cheap.le
    (Nat.cast_nonneg (α := ℝ) (scale (levels G)))]

omit [Fintype V] in
theorem extra (K : Edges V) (f : Sym2 V → ℝ) (p : ∀ e, 0 ≤ f e) :
    1 + ∑ e ∈ K, f e ≤ ∏ e ∈ K, (1+f e) := by
  induction K using Finset.induction_on with
  | empty => simp
  | @insert a K h ih =>
    rw [sum_insert h,prod_insert h]
    have q := sum_nonneg (s := K) (fun e _ => p e)
    nlinarith [p a]

def ratio (G : Graph V) (w : Weights V) (K : Edges V) :=
  ∏ e ∈ K, (w e:ℝ) / mass G w

omit [Fintype V] in
theorem ratio_le (w : Weights V) (h : K ⊆ G.E) : ratio G w K ≤ 1 := by
  unfold ratio
  apply le_trans _ (show (∏ _e ∈ K, (1:ℝ)) ≤ 1 by simp)
  apply prod_le_prod₀ (fun _ _ => by positivity)
  intro e he
  by_cases z : mass G w = 0
  · simp [z]
  exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero z))).mpr
    (Nat.cast_le.mpr (single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (h he)))

end
end MLWAS.Repair
