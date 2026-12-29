import Binary24
noncomputable section
open scoped Classical
open Finset Greedy
namespace Walsh
variable {I : Type} [Fintype I] (C : Cube I)

variable [Nonempty I]
def nextMode (j : I) : Idx I := (C.z,((j,C.z),false))

theorem lastSteps (hm : 2 ≤ (Fintype.card I:ℝ)) (j : I) (hj : j ≠ C.z) :
    let F := U C
    let W := R C
    let m := (Fintype.card I:ℝ)
    let L := (6*m) • A C
    let s := hot C
    let i := nextMode C j
    let Z := partP F W (amp C) (3*m) s i
    let P := (6*m) • (Y (I:=I))
    let e := (3*m)^2 + 9*m
    Trace L (dict F W s) P (N I - 1) e 3 ∧
    Maximal (L-P) (band (F.u i) 1) (band (W.u i) 1) (3/4) ∧
    Projection L (insert (probe F W i 1) (dict F W s)) Z ∧
    sqNorm (Z-P) = 3/4 ∧
    Trace L (insert (probe F W i 1) (dict F W s)) Z (N I) (e+3/4) (3/4) := by
  intro F W m L s i Z P e
  have hb (a : Idx I) : |amp C a| ≤ 3 := by
    by_cases h : a ∈ hot C
    · rw [high_amp C a h];norm_num
    exact (low C a h).trans (by norm_num)
  have hs : s.card = Fintype.card I := by simp [s,hot]
  have hr := run F W (amp C) (3*m) s (by unfold m;linarith) hb (high_amp C)
  rw [hs,ite_eq_right (Fintype.card_pos.ne'),show 1+2*Fintype.card I = N I - 1 by unfold N;omega] at hr
  have hi : i ∉ s := (cold C C.z j hj).1
  have z : amp C i = 3/2 := (cold C C.z j hj).2
  have hn : ∀ a ∉ s, |amp C a| ≤ amp C i := by rw [z];exact low C
  have b := (choosePair F W (amp C) (3*m) s i hi (by rw [z];norm_num) hn).1
  have p := part_proj F W (amp C) (3*m) s i hi
  have t := hr.more (probe F W i 1) _ _ b p
  have q := step1 F W (amp C) (3*m) s i
  have hL : input F W (amp C) (3*m) = L := target C
  have hP : doneP F W (amp C) (3*m) s = P := projected C
  rw [z,hP] at q
  rw [hL,hP] at hr
  rw [hL] at p
  rw [hL,hP,z] at b
  rw [hL,hP,q,ite_eq_right (by unfold N;omega),show N I - 1 + 1 = N I by unfold N;omega] at t
  norm_num at q t b
  exact ⟨hr,b,p,q,t⟩

theorem strict (hm : 2 ≤ (Fintype.card I:ℝ)) (j : I) (hj : j ≠ C.z) :
    let F := U C
    let W := R C
    let m := (Fintype.card I:ℝ)
    let s := hot C
    let i := nextMode C j
    let t := (6*m)⁻¹
    let Z := t • partP F W (amp C) (3*m) s i
    let e := (3*m)^2 + 9*m
    Trace (A C) (dict F W s) Y (N I - 1) (t^2*e) (t^2*3) ∧
    Maximal (A C - Y) (band (F.u i) 1) (band (W.u i) 1) (t*(3/4)) ∧
    Projection (A C) (insert (probe F W i 1) (dict F W s)) Z ∧
    sqNorm (Z - Y) = t^2 * (3/4) ∧ t^2 * (3/4) < t^2 * 3 ∧
    Trace (A C) (insert (probe F W i 1) (dict F W s)) Z (N I)
      (t^2*(e+3/4)) (t^2*(3/4)) ∧
    Real.sqrt (t^2*(e+3/4)) ≤ 4 * once (A C) := by
  intro F W m s i t Z e
  have hp : 0 < 6*m := by unfold m;linarith
  have ht : 0 < t := inv_pos.mpr hp
  have id : t*(6*m) = 1 := inv_mul_cancel₀ hp.ne'
  obtain ⟨p,b,v,q,z⟩ := lastSteps C hm j hj
  have h := p.scale ht.le
  have a := z.scale ht.le
  have k := b.scale ht.le
  have l := v.scale t
  rw [smul_sub] at k
  change t*(6*(Fintype.card I:ℝ)) = 1 at id
  simp only [smul_smul,id,one_smul] at h a k l
  refine ⟨h,k,l,?_,mul_lt_mul_of_pos_left (by norm_num) (by positivity),a,?_⟩
  · unfold Z
    rw [show Y (I:=I) = t • ((6*m) • Y (I:=I)) by rw [smul_smul,show t*(6*m)=1 from id,one_smul]]
    rw [← smul_sub,scale_sq,q]
  · rw [mass,show (4:ℝ)*(1/4)=1 by norm_num,Real.sqrt_le_one]
    have he : e+3/4 ≤ (6*m)^2 := by unfold e m;nlinarith
    apply (mul_le_mul_of_nonneg_left he (sq_nonneg t)).trans_eq
    rw [← mul_pow,show t*(6*m)=1 from id,one_pow]

theorem error (hm : 2 ≤ (Fintype.card I:ℝ)) (j : I) (hj : j ≠ C.z)
    {f g : Pt I → ℝ} (hf : Indicator f) (hg : Indicator g) :
    Real.sqrt (N I) * |val (A C - Y) f g| ≤ once (A C) := by
  have b := (strict C hm j hj).2.1
  have r := greedy b hf hg
  rw [b.2.2.1,mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (mul_pos b.1.2 b.2.1.2)).ne'] at r
  have u (x : Pt I → ℝ) (hx : Indicator x) : E x ≤ 1 := by
    have q := Enn (f:=fun i => 1 - x i) (fun i => by rcases hx.1 i with h|h <;> simp [h])
    rwa [Es,Ec,sub_nonneg] at q
  have v : Real.sqrt (E f * E g) ≤ 1 := Real.sqrt_le_one.mpr
    ((mul_le_mul (u f hf) (u g hg) hg.2.le zero_le_one).trans_eq (by ring))
  have pos : 0 < (Fintype.card I:ℝ) := by linarith
  have w := (div_le_iff₀ (Real.sqrt_pos.mpr (mul_pos hf.2 hg.2))).mp r
  have e := w.trans (mul_le_of_le_one_right (by positivity) v)
  rw [mass]
  apply (mul_le_mul_of_nonneg_left e (Real.sqrt_nonneg _)).trans
  have h : Real.sqrt (N I) ≤ 2*(Fintype.card I:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity),N]
    push_cast
    nlinarith
  field_simp
  linarith
end Walsh
