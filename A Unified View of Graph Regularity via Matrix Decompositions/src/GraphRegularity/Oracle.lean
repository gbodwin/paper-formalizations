import GraphRegularity.Core
noncomputable section
open scoped Classical RealInnerProductSpace
open Finset
namespace GraphRegularity.Oracle
variable {V : Type} [Fintype V]

-- The supplied algorithm only approximates the ordinary, unnormalized cut norm.
def Guarantee (find : Mat V → Cut V) (K : ℝ) : Prop :=
  ∀ R C, |rect R C| ≤ K * |rect R (find R)|

def raw (d : V → ℝ) (z : Vec (V × V)) : Mat V := fun p => z p * root d p
def decode (d : V → ℝ) (z : Vec (V × V)) : Mat V := fun p => z p / root d p

theorem dual (d : V → ℝ) (z : Vec (V × V)) (C : Cut V) :
    rect (raw d z) C = ⟪z,atom d C⟫ := by
  rw [rect,PiLp.inner_apply]
  apply sum_congr rfl
  intro p _
  rw [Real.inner_apply]
  simp [raw,atom,mul_ite]

theorem restore {d : V → ℝ} (hd : ∀ v, 0 < d v) (z : Vec (V × V)) :
    raw d z = full d (decode d z) := by
  funext p
  rw [raw,full,decode,← root_sq hd]
  have hp := root_pos hd p
  field_simp

theorem from_input (A : Mat V) {d : V → ℝ} (hd : ∀ v, 0 < d v) (z : Vec (V × V)) :
    raw d (input A d - z) = A - raw d z := by
  funext p
  change (A p / root d p - z p) * root d p = A p - z p * root d p
  rw [sub_mul,div_mul_cancel₀ _ (root_pos hd _).ne']

def factor (M τ s : ℝ) :=
  if |s| ≤ 2 * τ then 0 else (if 0 ≤ s then τ else -τ) / M^2

theorem descent (v u : Vec (V × V)) (M τ s : ℝ)
    (hm : 0 < M) (ht : 0 < τ) (hu : ‖u‖ ≤ M)
    (he : |s - ⟪v,u⟫| ≤ τ) (hs : 2*τ < |s|) :
    M^2 * ‖v - factor M τ s • u‖^2 + τ^2 < M^2 * ‖v‖^2 := by
  have hm' := pow_pos hm 2
  have hu' := pow_le_pow_left₀ (norm_nonneg u) hu 2
  have hpos : τ^2 < M^2 * factor M τ s * ⟪v,u⟫ := by
    rw [factor,ite_eq_right (not_le.mpr hs),mul_div_cancel₀ _ hm'.ne']
    rcases abs_le.mp he with ⟨h1,h2⟩
    split
    next h =>
      rw [abs_of_nonneg h] at hs
      nlinarith [mul_pos ht (show 0 < ⟪v,u⟫ - τ by linarith)]
    next h =>
      rw [abs_of_neg (lt_of_not_ge h)] at hs
      nlinarith [mul_pos ht (show 0 < -⟪v,u⟫ - τ by linarith)]
  have hb : M^2 * (factor M τ s)^2 * ‖u‖^2 ≤ τ^2 := by
    apply le_trans (mul_le_mul_of_nonneg_left hu' (by positivity))
    rw [factor,ite_eq_right (not_le.mpr hs)]
    split <;> field_simp <;> nlinarith
  rw [norm_sub_sq_real,inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  linarith only [hpos,hb]

variable (A : Mat V) (d : V → ℝ) (τ : ℝ) (find : Mat V → Cut V)

def query (z : Vec (V × V)) := find (A - raw d z)
def reading (z : Vec (V × V)) := rect (A - raw d z) (query A d find z)

def walk : ℕ → Vec (V × V)
  | 0 => 0
  | i+1 =>
    let y := walk i
    y + factor (mass d) τ (reading A d find y) • atom d (query A d find y)

theorem potential {Y : Vec (V × V)}
    (hd : ∀ v, 0 < d v) (hm : 0 < mass d) (ht : 0 < τ)
    (near : ∀ C, |rect (A - raw d Y) C| ≤ τ)
    (i : ℕ) (bad : 2*τ < |reading A d find (walk A d τ find i)|) :
    mass d ^ 2 * ‖Y - walk A d τ find i‖^2 + i * τ^2 ≤ mass d ^ 2 * ‖Y‖^2 := by
  induction i with
  | zero => simp [walk]
  | succ i ih =>
    let z := walk A d τ find i
    let C := query A d find z
    let s := reading A d find z
    have hs : 2*τ < |s| := by
      by_contra! h
      have hfix : walk A d τ find (i+1) = z := by
        rw [walk]
        change z + factor _ _ s • _ = z
        simp [factor,h]
      rw [hfix] at bad
      exact (not_lt_of_ge h) bad
    have he : |s - ⟪Y-z,atom d C⟫| ≤ τ := by
      change |rect (A - raw d z) C - _| ≤ τ
      rw [inner_sub_left,← dual,← dual,← rect_sub]
      have hh : A - raw d z - (raw d Y - raw d z) = A - raw d Y := sub_sub_sub_cancel_right _ _ _
      rw [← rect_sub,hh]
      exact near C
    have hg := descent (Y-z) (atom d C) _ _ _ hm ht (atom_bound hd C) he hs
    have ho := ih hs
    rw [walk,Nat.cast_succ]
    change mass d ^ 2 * ‖Y - (z + factor _ _ s • atom d C)‖^2 + _ ≤ _
    rw [← sub_sub]
    change mass d ^ 2 * ‖Y-z‖^2 + _ ≤ _ at ho
    linarith only [hg,ho]

theorem guarantee_walk {r : ℕ} {B K : ℝ}
    (hr : 0 < r) (h : Pseudo A d r B) (hm : 0 < mass d) (ht : 0 < τ)
    (enough : B < Real.sqrt r * τ) (hk : 0 ≤ K) (oracle : Guarantee find K) :
    ∀ C, |rect (A - full d (decode d (walk A d τ find r))) C| ≤ K * (2 * τ) := by
  obtain ⟨i,hi,he⟩ := lemma10 A hr h
  let Y := approx (input A d) (atom d) i
  have hn (C) : |rect (A - raw d Y) C| ≤ τ := by
    rw [restore h.1]
    have hh := (he C).trans_lt enough
    rw [mul_comm (Real.sqrt r)] at hh
    exact (lt_of_mul_lt_mul_right hh (Real.sqrt_nonneg _)).le
  have he' : mass d * ‖Y‖ < Real.sqrt r * τ :=
    (pseudo_mono A h hi.le).2.trans_lt enough
  have hb : |reading A d find (walk A d τ find r)| ≤ 2*τ := by
    by_contra! bad
    have hx := potential A d τ find h.1 hm ht hn r bad
    have hz := (sq_lt_sq₀ (mul_nonneg hm.le (norm_nonneg _)) (by positivity)).mpr he'
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)] at hz
    exact not_lt_of_ge ((le_add_of_nonneg_left
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans hx) hz
  intro C
  rw [← restore h.1]
  exact (oracle _ C).trans (mul_le_mul_of_nonneg_left hb hk)

end GraphRegularity.Oracle
