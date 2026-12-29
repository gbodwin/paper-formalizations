import MLWAS.Boost
namespace MLWAS.Repair
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : Graph V} {H F K : Edges V} {x y z : V}
  {S : Finset V} {d t i j a b k c N : ℕ} {D : Trip G}

variable {w : Weights V} {g : ℕ}

def discount (g : ℕ) : ℝ := ((4*g:ℕ):ℝ) / (((4*g:ℕ):ℝ)+1)

theorem discount_bound (h : k ≤ g) : (3:ℝ)/4 ≤ discount g ^ k := by
  let c := ((4*g:ℕ):ℝ)
  have hc : (4:ℝ)*k ≤ c := by unfold c; exact_mod_cast Nat.mul_le_mul_left 4 h
  have hp : 0 < c+1 := by unfold c; positivity
  have eq : discount g = 1 + -(1/(c+1)) := by
    change c / (c+1) = _
    field_simp
    ring
  rw [eq]
  refine le_trans ?_ (one_add_mul_le_pow ?_ k)
  · field_simp
    linarith
  · field_simp
    linarith [(Nat.cast_nonneg (α := ℝ) k)]

variable [Fintype V]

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
  obtain ⟨l,r,p,sm,paid⟩ := pay_once _ (toll_pos H D) ok.1 u
  have s := (pays miss paid (r.trans b)).trans sm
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
end MLWAS.Repair
