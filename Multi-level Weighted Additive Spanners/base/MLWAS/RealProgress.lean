import MLWAS.RealHubs
namespace MLWAS.Continuous
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : Graph V} {H F K : Edges V} {x y z : V}
  {S : Finset V} {d t i j : ℝ} {a b k c N : ℕ} {D : Trip G}
open Repair (hits bits imageOf avoids smallSets small_count small_mem pow_bits avoid_card
  hits_le in_avoid repeat_bound union_bound hubBits sample_size sample_sub Weights)

variable {w : Weights V} {g t : ℕ}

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

open Repair (discount discount_bound)

theorem boost_gain (low : LowCost w g H D) (hm : 0 < mass G w) (e : Sym2 V) :
    (w e:ℝ)/mass G w * (1+toll H D e) * discount g ≤
      (boost w H D e:ℝ) / mass G (boost w H D) := by
  have h := mass_boost low
  have hp := boost_pos hm H D
  rw [boost_eq]
  unfold discount
  have r := toll_pos H D e
  field_simp
  convert mul_le_mul_of_nonneg_right h
    (Nat.cast_nonneg (α := ℝ) (w e)) using 1 <;> ring

theorem progress (low : LowCost w g H D) (hm : 0 < mass G w) (miss : Miss H D)
    (hx : D.x ∈ S) (hy : D.y ∈ S) (ok : Spans G K (2*G.W) S) (h : K.card ≤ g) :
    ratio G w K * (3/2) ≤ ratio G (boost w H D) K := by
  obtain ⟨j,u,b⟩ := ok.2 _ hx _ hy _ D.path
  obtain ⟨l,r,p,sm,paid,_,_⟩ := pay_once _ (toll_pos H D) ok.1 u
  have s := (pays ok.1 miss paid (r.trans b)).trans sm
  have a : 2 ≤ ∏ e ∈ K, (1+toll H D e) := by
    apply le_trans _ (extra K _ (toll_pos H D))
    linarith
  unfold ratio
  apply le_trans _ (prod_le_prod₀ (s := K) (fun e _ => ?_) (fun e _ => boost_gain low hm e))
  · rw [prod_mul_distrib,prod_mul_distrib,prod_const,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun _ _ => by positivity))
    convert mul_le_mul a (discount_bound h) (by norm_num) (by linarith) using 1
    norm_num
  · have := toll_pos H D e
    unfold discount
    positivity

inductive Updates (G : Graph V) (S : Finset V) (g : ℕ) : ℕ → Weights V → Prop
  | start : Updates G S g 0 (fun _ => 1)
  | step {w : Weights V} {t : ℕ} {H : Edges V} {D : Trip G} :
    Updates G S g t w → D.x ∈ S → D.y ∈ S → Miss H D → LowCost w g H D →
      Updates G S g (t+1) (boost w H D)

theorem update_mass (h : Updates G S g t w) (m : 0 < G.E.card) : 0 < mass G w := by
  induction h with
  | start => simpa [mass] using m
  | step _ _ _ _ _ ih => exact boost_pos ih _ _

theorem grows (h : Updates G S g t w) (m : 0 < G.E.card)
    (ok : Spans G K (2*G.W) S) (hk : K.card ≤ g) :
    (3/2:ℝ)^t ≤ (G.E.card:ℝ)^K.card * ratio G w K := by
  induction h with
  | start =>
    simp only [ratio,mass,sum_const,smul_eq_mul,mul_one,Nat.cast_one,prod_const,pow_zero]
    rw [← mul_pow,mul_one_div,div_self (by positivity),one_pow]
  | step prev x y miss low ih =>
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right ih (by norm_num)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (progress low (update_mass prev m) miss x y ok hk) (by positivity))

def cap (G : Graph V) (g : ℕ) := 2*(bits G.E.card*g+1)

theorem exhausted (h : Updates G S g (cap G g) w) (m : 0 < G.E.card)
    (ok : Spans G K (2*G.W) S) : g < K.card := by
  by_contra! hk
  have a := (grows h m ok hk).trans (mul_le_of_le_one_right (by positivity) (ratio_le w ok.1))
  unfold cap at a
  rw [pow_mul] at a
  have cc : (G.E.card:ℝ)^K.card ≤ (2:ℝ)^(bits G.E.card*g) := by
    rw [pow_mul]
    apply le_trans (pow_le_pow_right₀ (by exact_mod_cast m : (1:ℝ) ≤ G.E.card) hk)
    exact_mod_cast Nat.pow_le_pow_left (pow_bits G.E.card).le g
  have b := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num : (2:ℝ) ≤ (3/2:ℝ)^2) (bits G.E.card*g+1)
  rw [pow_succ] at b
  linarith [b.trans (a.trans cc),show (0:ℝ) < 2^(bits G.E.card*g) by positivity]

end
end MLWAS.Continuous

