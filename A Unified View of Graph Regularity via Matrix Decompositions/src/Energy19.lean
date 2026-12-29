import GraphRegularity.Short
import GraphRegularity.Bounds

noncomputable section
open scoped Classical RealInnerProductSpace
open Finset
namespace GraphRegularity.Uniform
open Oracle
variable {V J L : Type} [Fintype V] [Fintype J] [Fintype L]

def coarse (A : Mat V) (d : V → ℝ) (f : V → J) := full d (averaged A d f)
def proj (A : Mat V) (d : V → ℝ) (f : V → J) := input (coarse A d f) d
def Split (g : V → L) (f : V → J) := ∀ i j, g i = g j → f i = f j
def Sees (g : V → L) (C : Cut V) :=
  ∀ p q : V × V, block g p = block g q → inside C p = inside C q

omit [Fintype J] in
theorem preserve (A : Mat V) {d : V → ℝ} (hd : ∀ i, 0 < d i) (f : V → J) (b : J × J) :
    ∑ p ∈ cell f b, coarse A d f p = ∑ p ∈ cell f b, A p := by
  by_cases h : (cell f b).Nonempty
  · have pos : 0 < weight d f b := sum_pos (fun p _ => pow_pos (root_pos hd p) 2) h
    calc
      _ = weight d f b * density A d f b := by
        rw [weight,sum_mul]
        apply sum_congr rfl
        intro p hp
        have e : block f p = b := (mem_filter.mp hp).2
        rw [coarse,full,averaged,e,root_sq hd]
      _ = _ := by rw [density,mul_div_cancel₀ _ pos.ne']
  · simp [not_nonempty_iff_eq_empty.mp h]

theorem stable (A : Mat V) {d : V → ℝ} (hd : ∀ i, 0 < d i) (f : V → J)
    (F : Mat V) (hF : ∀ p q, block f p = block f q → F p = F q) :
    ∑ p, (A p - coarse A d f p) * F p = 0 := by
  rw [← sum_fiberwise univ (block f)]
  apply sum_eq_zero
  intro b _
  change ∑ p ∈ cell f b, _ = 0
  rcases (cell f b).eq_empty_or_nonempty with h|⟨q,hq⟩
  · simp [h]
  calc
    _ = (∑ p ∈ cell f b, (A p - coarse A d f p)) * F q := by
      rw [sum_mul]
      exact sum_congr rfl fun p hp => congrArg (_ * ·) (hF p q
        ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm))
    _ = 0 := by rw [sum_sub_distrib,preserve A hd,sub_self,zero_mul]

theorem visible (A : Mat V) {d : V → ℝ} (hd : ∀ i, 0 < d i) (f : V → J)
    {C : Cut V} (h : Sees f C) : rect A C = rect (coarse A d f) C := by
  have k := stable A hd f (fun p => if inside C p then 1 else 0)
    (fun p q e => by rw [h p q e])
  rw [← sub_eq_zero,← rect_sub,rect]
  simpa [mul_ite] using k

omit [Fintype L] in
theorem orthog (A : Mat V) {d : V → ℝ} (hd : ∀ i, 0 < d i) {g : V → J} {f : V → L}
    (h : Split g f) : ⟪input A d - proj A d g,proj A d f⟫ = 0 := by
  have k := stable A hd g (averaged A d f) (fun p q e => by
    rw [averaged,averaged,block,block,h _ _ (congrArg Prod.fst e),h _ _ (congrArg Prod.snd e)])
  rw [PiLp.inner_apply]
  apply Eq.trans _ k
  apply sum_congr rfl
  intro p _
  rw [Real.inner_apply]
  change (A p / root d p - coarse A d g p / root d p) *
    (d p.1 * d p.2 * averaged A d f p / root d p) = _
  rw [← root_sq hd p]
  have pos := root_pos hd p
  field_simp

theorem contraction (A : Mat V) {d : V → ℝ} (hd : ∀ i, 0 < d i) (f : V → J) :
    ‖proj A d f‖^2 ≤ ‖input A d‖^2 := by
  have e := orthog A hd (f := f) (g := f) (fun _ _ h => h)
  rw [inner_sub_left,real_inner_self_eq_norm_sq] at e
  have h := sq_nonneg ‖input A d - proj A d f‖
  rw [norm_sub_sq_real] at h
  linarith only [h,e]

theorem gap (A : Mat V) {d : V → ℝ} (hd : ∀ i, 0 < d i) {g : V → J} {f : V → L}
    (h : Split g f) :
    ‖proj A d g - proj A d f‖^2 = ‖proj A d g‖^2 - ‖proj A d f‖^2 := by
  have i := orthog A hd h
  have j := orthog A hd (g := f) (f := f) (fun _ _ e => e)
  rw [inner_sub_left] at i j
  rw [real_inner_self_eq_norm_sq] at j
  rw [norm_sub_sq_real]
  linarith only [i,j]

omit [Fintype L] [Fintype J] in
theorem dist (A : Mat V) {d : V → ℝ} (hd : ∀ i, 0 < d i) (f : V → J) (g : V → L) :
    ∑ p, |(coarse A d g - coarse A d f) p| ≤ mass d * ‖proj A d g - proj A d f‖ := by
  let z := proj A d g - proj A d f
  have e (p : V × V) : (coarse A d g - coarse A d f) p = root d p * z p := by
    change coarse A d g p - coarse A d f p =
      root d p * (coarse A d g p / root d p - coarse A d f p / root d p)
    rw [← sub_div,mul_div_cancel₀ _ (root_pos hd p).ne']
  simp_rw [e,abs_mul,abs_of_pos (root_pos hd _)]
  apply le_of_sq_le_sq _ (mul_nonneg (mass_nn hd) (norm_nonneg _))
  rw [mul_pow,EuclideanSpace.real_norm_sq_eq,← root_sum hd]
  simpa only [sq_abs] using sum_mul_sq_le_sq_mul_sq univ (root d) (fun p => |z p|)

end GraphRegularity.Uniform

namespace GraphRegularity.Uniform
open Oracle
variable {V J L : Type} [Fintype V] [Fintype J] [Fintype L]

theorem cut_sum {R : Mat V} {δ : ℝ} (h : ∀ C, |rect R C| ≤ δ)
    (C : J × J → Cut V) : tests R C ≤ (Fintype.card J:ℝ)^2 * δ := by
  apply (sum_le_sum (s := univ) (fun b _ => h (C b))).trans
  simp [Fintype.card_prod,sq]

theorem progress (A Y : Mat V) {d : V → ℝ} (hd : ∀ i, 0 < d i) {f : V → J} (g : V → L)
    {C : J × J → Cut V} (hc : Within f C) (hm : ∀ b, Sees g (C b))
    {δ : ℝ} (near : ∀ D, |rect (A-Y) D| ≤ δ) :
    tests (A - coarse A d f) C ≤
      2*(Fintype.card J:ℝ)^2 * δ + mass d * ‖proj Y d g - proj Y d f‖ := by
  have u : tests (Y - coarse Y d f) C ≤ mass d * ‖proj Y d g - proj Y d f‖ := by
    apply le_trans (b := tests (coarse Y d g - coarse Y d f) C)
    · apply sum_le_sum
      intro b _
      rw [rect_sub,rect_sub,visible Y hd g (hm b)]
    exact (tests_le _ hc).trans (dist Y hd f g)
  have v : tests (coarse Y d f - coarse A d f) C ≤ (Fintype.card J:ℝ)^2 * δ := by
    have h : coarse Y d f - coarse A d f = coarse (Y-A) d f := by
      funext p
      simp [coarse,full,averaged,density,sum_sub_distrib,sub_div,mul_sub]
    rw [h]
    apply (averaged_tests _ hd _ hc).trans
    apply cut_sum
    intro D
    have e := near D
    rw [rect_sub,abs_sub_comm,← rect_sub]; exact e
  have h1 := triangle (A-Y) (Y-coarse Y d f) C
  have h2 := triangle (A-coarse Y d f) (coarse Y d f-coarse A d f) C
  rw [sub_add_sub_cancel] at h1 h2
  linarith only [cut_sum near C,h1,h2,u,v]

end GraphRegularity.Uniform
