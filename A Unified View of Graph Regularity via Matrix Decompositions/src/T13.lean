import GraphRegularity.Core
import Mathlib.Analysis.MeanInequalities

noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.FiniteUpper

-- The probability weights need not be strictly positive.
theorem holder_step {I : Type} [Fintype I] (w x : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, w i = 1)
    {q p : ℝ} (hq : 0 < q) (hqp : q ≤ p) :
    (∑ i, w i * x i ^ q) ^ (1/q) ≤ (∑ i, w i * x i ^ p) ^ (1/p) := by
  rcases hqp.eq_or_lt with h | h
  · rw [h]
  have hp := hq.trans h
  let a := q / p
  let b := 1 - a
  have ha : 0 < a := div_pos hq hp
  have hb : 0 < b := sub_pos.mpr ((div_lt_one hp).mpr h)
  have hab : a + b = 1 := by unfold b; ring
  let u := fun i => w i * x i ^ p
  have hu (i) : 0 ≤ u i := mul_nonneg (hw i) (Real.rpow_nonneg (hx i) p)
  have hh := Real.inner_le_Lp_mul_Lq_of_nonneg univ (f := fun i => u i ^ a)
    (g := fun i => w i ^ b) (Real.holderConjugate_one_div ha hb hab)
    (fun i _ => Real.rpow_nonneg (hu i) a) (fun i _ => Real.rpow_nonneg (hw i) b)
  have collapse (y z : ℝ) (hy : 0 ≤ y) (hz : 0 < z) :
      (y ^ z) ^ (1 / z) = y := by
    rw [one_div, Real.rpow_rpow_inv hy hz.ne']
  have prod (i) : u i ^ a * w i ^ b = w i * x i ^ q := by
    unfold u
    rw [Real.mul_rpow (hw i) (Real.rpow_nonneg (hx i) p),
      ← Real.rpow_mul (hx i),show p*a=q by unfold a; field_simp,
      mul_right_comm, ← Real.rpow_add_of_nonneg (hw i) ha.le hb.le, hab,Real.rpow_one]
  simp_rw [prod, fun i => collapse (u i) a (hu i) ha,
    fun i => collapse (w i) b (hw i) hb,hs,Real.one_rpow,mul_one,one_div,inv_inv] at hh
  apply le_trans (Real.rpow_le_rpow
    (sum_nonneg fun i _ => mul_nonneg (hw i) (Real.rpow_nonneg (hx i) q)) hh
    (by positivity : 0 ≤ 1 / q))
  rw [← Real.rpow_mul (sum_nonneg fun i _ => hu i),
    show a * (1/q) = 1/p by unfold a; field_simp]

variable {V L : Type} [Fintype V] [Fintype L]

-- Count a diagonal entry once and every off-diagonal pair once.
def edges (G : Graph V) : ℝ :=
  ∑ z : V × V, if z.1 = z.2 then G.adj z else G.adj z / 2

theorem edges_nonneg (G : Graph V) : 0 ≤ edges G := by
  apply sum_nonneg
  intro z _
  split
  · exact G.adj_nonneg _
  · exact div_nonneg (G.adj_nonneg _) (by norm_num)

theorem edges_loopless (G : Graph V) (h : ∀ x, G.edge (x,x) = 0) :
    edges G = total G.adj / 2 := by
  rw [edges,total,sum_div]
  apply sum_congr rfl
  rintro ⟨x,y⟩ _
  by_cases e : x = y
  · subst y
    simp [Graph.adj,full,h]
  · simp [e]

def volume (G : Graph V) (f : V → L) (l : L) :=
  ∑ v, if f v = l then G.node v else 0

def pairVol (G : Graph V) (f : V → L) (z : L × L) :=
  volume G f z.1 * volume G f z.2

omit [Fintype L] in
theorem pairVol_eq (G : Graph V) (f : V → L) (z : L × L) :
    pairVol G f z = weight G.node f z := by
  rw [weight_factor f G.positive]
  simp [pairVol, volume, side]

-- Definition 6, finite exponents. Labels are required to be occupied.
def regular (G : Graph V) (C η p : ℝ) : Prop :=
  ∀ (J : Type) [Fintype J] (f : V → J), Function.Surjective f →
    (Fintype.card J : ℝ) ≤ η⁻¹ →
    (∑ z, pairVol G f z / mass G.node ^ 2 *
      ((∑ v ∈ cell f z, G.adj v) / pairVol G f z) ^ p) ^ (1/p) ≤
        C * edges G / mass G.node ^ 2

theorem regular_iff (G : Graph V) (C η p : ℝ) :
    regular G C η p ↔
    ∀ (J : Type) [Fintype J] (f : V → J), Function.Surjective f →
      (Fintype.card J : ℝ) ≤ η⁻¹ →
      (∑ z, weight G.node f z / mass G.node ^ 2 *
        density G.adj G.node f z ^ p) ^ (1/p) ≤ C * edges G / mass G.node ^ 2 := by
  simp only [regular,pairVol_eq,density]

omit [Fintype L] in
theorem pairVol_pos (G : Graph V) (f : V → L) (hs : Function.Surjective f) (z : L × L) :
    0 < pairVol G f z := by
  have pos (l : L) : 0 < volume G f l := by
    obtain ⟨v,hv⟩ := hs l
    apply sum_pos'
    · intro i _
      split
      · exact (G.positive _).le
      · exact le_rfl
    · exact ⟨v,mem_univ _,by simpa only [hv, ite_true] using G.positive v⟩
  exact mul_pos (pos _) (pos _)

variable {G : Graph V} {C η p q : ℝ}

-- v5 L1930–1933, with no increase in C.
theorem lower_exponent (h : regular G C η p) (hq : 0 < q) (hqp : q ≤ p) :
    regular G C η q := by
  rw [regular_iff] at h ⊢
  intro J inst f hs hc
  rcases isEmpty_or_nonempty V with hem | hn
  · simp [mass,Real.zero_rpow (inv_ne_zero hq.ne')]
  have hm : 0 < mass G.node := sum_pos (fun v _ => G.positive v) univ_nonempty
  refine (holder_step (fun z => weight G.node f z / mass G.node ^ 2)
    (density G.adj G.node f) (fun z => div_nonneg (weight_nonneg _ _ _) (sq_nonneg _))
    (fun z => div_nonneg (sum_nonneg fun v _ => G.adj_nonneg _) (weight_nonneg _ _ _))
    ?_ hq hqp).trans (h J f hs hc)
  rw [← sum_div,total_weight G.positive,div_self (by positivity)]

theorem prefix_bound {r : ℕ} (h : regular G C η 2) (hC : 0 ≤ C)
    (hr : (4:ℝ)^r ≤ η⁻¹) : Pseudo G.adj G.node r (C * edges G) := by
  refine ⟨G.positive,?_⟩
  have hB := mul_nonneg hC (edges_nonneg G)
  rcases isEmpty_or_nonempty V with hem | hn
  · simpa [mass] using hB
  obtain ⟨R,c,he⟩ := cuts G.adj G.positive r
  obtain ⟨f,hf⟩ := refinement R c he
  let g := Set.rangeFactorization f
  have hcard : (Fintype.card (Set.range f) : ℝ) ≤ η⁻¹ := by
    have hle := Fintype.card_le_of_injective (Subtype.val : Set.range f → Label r)
      Subtype.val_injective
    rw [label_card] at hle
    exact le_trans (by exact_mod_cast hle : (Fintype.card (Set.range f) : ℝ) ≤ 4^r) hr
  have hu := (regular_iff G C η 2).mp h _ g Set.rangeFactorization_surjective hcard
  have hb := projection_bound G.adj r G.positive g
    (fun x y hx hy => hf x y (congrArg Subtype.val hx) (congrArg Subtype.val hy))
  have hm : 0 < mass G.node := sum_pos (fun v _ => G.positive v) univ_nonempty
  simp_rw [Real.rpow_two, div_mul_eq_mul_div] at hu
  rw [← sum_div, ← Real.sqrt_eq_rpow,Real.sqrt_le_iff,div_pow] at hu
  have ht := hu.2
  rw [div_le_div_iff₀ (by positivity) (by positivity),sq (mass G.node ^ 2),← mul_assoc] at ht
  have ht' := le_of_mul_le_mul_right ht (by positivity : 0 < mass G.node ^ 2)
  apply le_of_sq_le_sq _ hB
  rw [mul_pow,mul_comm]
  exact (mul_le_mul_of_nonneg_right hb (sq_nonneg _)).trans ht'

def logRounds (η : ℝ) := ⌊Real.log (η⁻¹) / Real.log 4⌋₊

theorem scale (hη : 0 < η) (hu : η ≤ 1) :
    (4:ℝ)^logRounds η ≤ η⁻¹ ∧ η⁻¹ < (4:ℝ)^(logRounds η + 1) := by
  have hi : 1 ≤ η⁻¹ := (one_le_inv₀ hη).mpr hu
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  constructor
  · rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow]
    exact (le_div_iff₀ h4).mp (Nat.floor_le (div_nonneg (Real.log_nonneg hi) h4.le))
  · rw [← Real.log_lt_log_iff (by positivity) (by positivity),Real.log_pow,
      Nat.cast_add,Nat.cast_one]
    exact (div_lt_iff₀ h4).mp (Nat.lt_floor_add_one _)

-- For η > 1 the floor in the naturals is zero, so no promise is needed.
theorem theorem13_finite (hη : 0 < η) (hC : 0 ≤ C) (hp : 2 ≤ p)
    (h : regular G C η p) : Pseudo G.adj G.node (logRounds η) (C * edges G) := by
  rcases le_or_gt η 1 with hu | hu
  · exact prefix_bound (lower_exponent h (by norm_num) hp) hC (scale hη hu).1
  have hzero : logRounds η = 0 := by
    apply Nat.floor_eq_zero.mpr
    apply lt_of_le_of_lt (div_nonpos_of_nonpos_of_nonneg _ (Real.log_nonneg (by norm_num))) zero_lt_one
    rw [Real.log_inv]
    exact neg_nonpos.mpr (Real.log_nonneg hu.le)
  refine ⟨G.positive,?_⟩
  simpa [hzero,approx,stage] using mul_nonneg hC (edges_nonneg G)


open scoped RealInnerProductSpace

def blockCut (f : V → L) (b : L × L) : Cut V :=
  (fun i => decide (f i = b.1), fun i => decide (f i = b.2))

def blockSpan (G : Graph V) (f : V → L) : Submodule ℝ (Vec (V × V)) :=
  Submodule.span ℝ (Set.range fun b => atom G.node (blockCut f b))

def projected (G : Graph V) (f : V → L) :=
  (blockSpan G f).starProjection (input G.adj G.node)

omit [Fintype V] [Fintype L] in
theorem in_block (f : V → L) (b : L × L) (v : V × V) :
    inside (blockCut f b) v = true ↔ (f v.1,f v.2) = b := by
  rcases b with ⟨i,j⟩
  simp [blockCut,inside]

theorem block_coefficients (G : Graph V) (f : V → L) :
    ∃ c : L × L → ℝ, ∀ v, projected G f v = c (f v.1,f v.2) * root G.node v := by
  have h : projected G f ∈ blockSpan G f :=
    (blockSpan G f).starProjection_apply_mem _
  rw [blockSpan, Submodule.mem_span_range_iff_exists_fun] at h
  obtain ⟨c,hc⟩ := h
  refine ⟨c,fun v => ?_⟩
  rw [← hc]
  let ev := PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : V × V => ℝ) v
  change ev _ = _
  rw [map_sum]
  simp [ev,atom,in_block]

-- Equation (5) in scaled Euclidean coordinates.
theorem equation5 (G : Graph V) (f : V → L) (hs : Function.Surjective f)
    (v : V × V) : projected G f v / root G.node v = density G.adj G.node f (f v.1,f v.2) := by
  obtain ⟨c,hc⟩ := block_coefficients G f
  let b := (f v.1,f v.2)
  have hb : atom G.node (blockCut f b) ∈ blockSpan G f :=
    Submodule.subset_span ⟨b,rfl⟩
  have hz : ⟪input G.adj G.node - projected G f,atom G.node (blockCut f b)⟫ = 0 :=
    Submodule.starProjection_inner_eq_zero _ _ hb
  have he : (∑ p ∈ cell f b, (G.adj p - c b * root G.node p ^ 2)) = 0 := by
    rw [← hz,PiLp.inner_apply,cell,sum_filter]
    apply sum_congr rfl
    intro p _
    rw [Real.inner_apply,mul_comm ((input G.adj G.node - projected G f) p)]
    change _ = (if inside (blockCut f b) p then root G.node p else 0) *
      (G.adj p / root G.node p - projected G f p)
    rw [if_congr (in_block f b p) rfl rfl]
    split
    · next hp =>
      rw [hc,hp]
      have hr := root_pos G.positive p
      field_simp
    · simp
  rw [sum_sub_distrib,← mul_sum] at he
  have hw := pairVol_pos G f hs b
  rw [pairVol_eq] at hw
  rw [hc,mul_div_cancel_right₀ _ (root_pos G.positive v).ne']
  exact (eq_div_iff hw.ne').mpr (sub_eq_zero.mp he).symm

theorem block_energy (G : Graph V) (f : V → L) (hs : Function.Surjective f) :
    ‖projected G f‖ ^ 2 = ∑ b, pairVol G f b * density G.adj G.node f b ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq,← sum_fiberwise univ (fun p : V × V => (f p.1,f p.2))]
  apply sum_congr rfl
  intro b _
  rw [pairVol_eq,weight,sum_mul]
  apply sum_congr rfl
  intro v hv
  have he : (f v.1,f v.2) = b := (mem_filter.mp hv).2
  rw [(div_eq_iff (root_pos G.positive v).ne').mp (equation5 G f hs v),he,mul_pow,mul_comm]

theorem logarithmic (hη : 0 < η) (hsmall : η ≤ 1/16) :
    Real.log η⁻¹ / Real.log 4 / 2 ≤ (logRounds η : ℝ) ∧
    (logRounds η : ℝ) ≤ Real.log η⁻¹ / Real.log 4 := by
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have h2 : 2 ≤ Real.log η⁻¹ / Real.log 4 := by
    rw [le_div_iff₀ h4, ← show Real.log ((4:ℝ)^2) = 2 * Real.log 4 by
      rw [Real.log_pow]; norm_num, Real.log_le_log_iff (by norm_num) (by positivity)]
    rw [← one_div,le_div_iff₀ hη]
    linarith
  exact ⟨by unfold logRounds; linarith only [h2,Nat.lt_floor_add_one (Real.log η⁻¹ / Real.log 4)],
    Nat.floor_le (by linarith)⟩

-- The literal increment formulation in Definition 5.
theorem theorem13_increments [Nonempty V] (hη : 0 < η) (hC : 0 ≤ C) (hp : 2 ≤ p)
    (h : regular G C η p) :
    Real.sqrt (∑ i ∈ range (logRounds η),
      phi (input G.adj G.node) (atom G.node) i ^ 2) ≤ C * edges G / mass G.node := by
  have hm : 0 < mass G.node := sum_pos (fun v _ => G.positive v) univ_nonempty
  rw [energy,Real.sqrt_sq (norm_nonneg _),le_div_iff₀ hm,mul_comm]
  exact (theorem13_finite hη hC hp h).2

-- Alternate undirected convention. Only an internal nonloop pair has
-- two representatives in the same ordered block.
def once (G : Graph V) (f : V → L) (b : L × L) :=
  ∑ v ∈ cell f b, if b.1 = b.2 ∧ v.1 ≠ v.2 then G.adj v / 2 else G.adj v

def regularOnce (G : Graph V) (C η p : ℝ) : Prop :=
  ∀ (J : Type) [Fintype J] (f : V → J), Function.Surjective f →
    (Fintype.card J : ℝ) ≤ η⁻¹ →
    (∑ z, pairVol G f z / mass G.node ^ 2 *
      (once G f z / pairVol G f z) ^ p) ^ (1/p) ≤ C * edges G / mass G.node ^ 2

omit [Fintype L] in
theorem block_comparison (G : Graph V) (f : V → L) (b : L × L) :
    (∑ v ∈ cell f b, G.adj v) ≤ 2 * once G f b := by
  rw [once,mul_sum]
  apply sum_le_sum
  intro v _
  split <;> linarith only [G.adj_nonneg v]

theorem convert_once (h : regularOnce G C η p) (hp : 0 < p) :
    regular G (2*C) η p := by
  intro J inst f hs hc
  let w := fun b => pairVol G f b / mass G.node ^ 2
  let x := fun b => once G f b / pairVol G f b
  have hw (b) : 0 ≤ w b := div_nonneg (pairVol_pos G f hs b).le (sq_nonneg _)
  have hx (b) : 0 ≤ x b := by
    apply div_nonneg _ (pairVol_pos G f hs b).le
    apply sum_nonneg
    intro v _
    split
    · exact div_nonneg (G.adj_nonneg _) (by norm_num)
    · exact G.adj_nonneg _
  have ht : 0 ≤ ∑ b, w b * x b ^ p :=
    sum_nonneg fun b _ => mul_nonneg (hw b) (Real.rpow_nonneg (hx b) p)
  have hm := mul_le_mul_of_nonneg_left (h J f hs hc) (by norm_num : (0:ℝ) ≤ 2)
  rw [mul_assoc 2 C, mul_div_assoc 2]
  apply le_trans _ hm
  have hscl : 2 * (∑ b, w b * x b ^ p) ^ (1/p) =
      ((2:ℝ)^p * (∑ b, w b * x b ^ p)) ^ (1/p) := by
    rw [Real.mul_rpow (by positivity) ht,one_div,Real.rpow_rpow_inv (by norm_num) hp.ne']
  change _ ≤ 2 * (∑ b, w b * x b ^ p) ^ (1/p)
  rw [hscl,mul_sum]
  apply Real.rpow_le_rpow _ _ (by positivity)
  · exact sum_nonneg fun b _ => mul_nonneg (hw b)
      (Real.rpow_nonneg (div_nonneg (sum_nonneg fun v _ => G.adj_nonneg _)
        (pairVol_pos G f hs b).le) _)
  apply sum_le_sum
  intro b _
  rw [mul_left_comm,← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (hx b)]
  apply mul_le_mul_of_nonneg_left _ (hw b)
  apply Real.rpow_le_rpow (div_nonneg (sum_nonneg fun v _ => G.adj_nonneg _)
    (pairVol_pos G f hs b).le) _ hp.le
  rw [show 2 * x b = 2 * once G f b / pairVol G f b from (mul_div_assoc _ _ _).symm]
  exact div_le_div_of_nonneg_right (block_comparison G f b) (pairVol_pos G f hs b).le

theorem theorem13_once (hη : 0 < η) (hC : 0 ≤ C) (hp : 2 ≤ p)
    (h : regularOnce G C η p) :
    Pseudo G.adj G.node (logRounds η) (2*C * edges G) :=
  theorem13_finite hη (by positivity) hp (convert_once h (by linarith))

end GraphRegularity.FiniteUpper
