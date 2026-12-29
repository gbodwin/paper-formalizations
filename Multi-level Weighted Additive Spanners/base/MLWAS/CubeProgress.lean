import MLWAS.LongHit
namespace MLWAS.Continuous.Cube
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : Graph V} {H F K : Edges V} {x y z : V}
  {S : Finset V} {d t i j : ℝ} {a b k c N : ℕ} {D : Trip G}
open Repair (hits bits imageOf avoids smallSets small_count small_mem pow_bits avoid_card
  hits_le in_avoid repeat_bound union_bound hubBits sample_size sample_sub Weights)

variable {w : Weights V} {g t : ℕ}


variable [Fintype V]
structure Size (V : Type) [Fintype V] where
  k : ℕ
  pos : 0 < k
  cube : Fintype.card V ≤ k*k*k

def boost (p : Size V) (w : Weights V) (H : Edges V) (D : Trip G) : Weights V :=
  fun e => w e * (p.k + (if e ∈ block H D p.k then p.k else 0) +
    (if e ∈ wide D then 1 else 0))

variable {p : Size V}

theorem boost_eq (p : Size V) (w : Weights V) (H : Edges V) (D : Trip G) (e : Sym2 V) :
    (boost p w H D e:ℝ) = p.k * (w e:ℝ) * (1 + charge p.k H D e) := by
  have pos := p.pos
  unfold boost charge
  split_ifs <;> push_cast <;> field_simp <;> ring

theorem boost_pos (p : Size V) (h : 0 < mass G w) (H : Edges V) (D : Trip G) :
    0 < mass G (boost p w H D) := by
  apply h.trans_le
  apply sum_le_sum
  intro e _
  have := p.pos
  exact Nat.le_mul_of_pos_right _ (by positivity)

def LowCost (p : Size V) (w : Weights V) (g : ℕ) (H : Edges V) (D : Trip G) :=
  ((4*g:ℕ):ℝ) * ∑ i, charge p.k H D (pick G w i) < mass G w

theorem mass_boost (cheap : LowCost p w g H D) :
    ((4*g:ℕ):ℝ) * mass G (boost p w H D) ≤
      (p.k:ℝ) * ((4*g:ℕ)+1:ℝ) * mass G w := by
  unfold LowCost at cheap
  rw [pick_sum] at cheap
  have eq : (mass G (boost p w H D):ℝ) = (p.k:ℝ) *
      ((mass G w:ℝ) + ∑ e ∈ G.E, (w e:ℝ)*charge p.k H D e) := by
    unfold mass
    rw [Nat.cast_sum,Nat.cast_sum,← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [boost_eq]
    ring
  rw [eq]
  linarith only [mul_le_mul_of_nonneg_left cheap.le
    (Nat.cast_nonneg (α := ℝ) (p.k))]

open Repair (discount discount_bound)

theorem boost_gain (low : LowCost p w g H D) (hm : 0 < mass G w) (e : Sym2 V) :
    (w e:ℝ)/mass G w * (1+charge p.k H D e) * discount g ≤
      (boost p w H D e:ℝ) / mass G (boost p w H D) := by
  have h := mass_boost low
  have hp := boost_pos p hm H D
  rw [boost_eq]
  unfold discount
  have pos := p.pos
  have r := positive_fee p.k H D e
  field_simp
  convert mul_le_mul_of_nonneg_right h
    (Nat.cast_nonneg (α := ℝ) (w e)) using 1 <;> ring

theorem progress (low : LowCost p w g H D) (hm : 0 < mass G w) (miss : Miss H D)
    (hx : D.x ∈ S) (hy : D.y ∈ S) (ok : Spans G K (2*G.W) S) (h : K.card ≤ g) :
    ratio G w K * (3/2) ≤ ratio G (boost p w H D) K := by
  obtain ⟨j,u,b⟩ := ok.2 _ hx _ hy _ D.path
  obtain ⟨l,r,fee,sm,paid,_,_⟩ := pay_once _ (positive_fee p.k H D) ok.1 u
  have s := (charged p.pos ok.1 paid (r.trans b) miss).trans sm
  have a : 2 ≤ ∏ e ∈ K, (1+charge p.k H D e) := by
    apply le_trans _ (extra K _ (positive_fee p.k H D))
    linarith
  unfold ratio
  apply le_trans _ (prod_le_prod₀ (s := K) (fun e _ => ?_) (fun e _ => boost_gain low hm e))
  · rw [prod_mul_distrib,prod_mul_distrib,prod_const,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun _ _ => by positivity))
    convert mul_le_mul a (discount_bound h) (by norm_num) (by linarith) using 1
    norm_num
  · have := positive_fee p.k H D e
    unfold discount
    positivity

inductive Updates (p : Size V) (G : Graph V) (S : Finset V) (g : ℕ) : ℕ → Weights V → Prop
  | start : Updates p G S g 0 (fun _ => 1)
  | step {w : Weights V} {t : ℕ} {H : Edges V} {D : Trip G} :
    Updates p G S g t w → D.x ∈ S → D.y ∈ S → Miss H D → LowCost p w g H D →
      Updates p G S g (t+1) (boost p w H D)

theorem update_mass (h : Updates p G S g t w) (m : 0 < G.E.card) : 0 < mass G w := by
  induction h with
  | start => simpa [mass] using m
  | step _ _ _ _ _ ih => exact boost_pos p ih _ _

theorem grows (h : Updates p G S g t w) (m : 0 < G.E.card)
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



theorem exhausted (h : Updates p G S g (cap G g) w) (m : 0 < G.E.card)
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
end MLWAS.Continuous.Cube

