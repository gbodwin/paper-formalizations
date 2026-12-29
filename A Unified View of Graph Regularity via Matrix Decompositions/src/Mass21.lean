import Witness21
noncomputable section
open scoped Classical
open Finset
namespace Greedy
variable {V I : Type} [Fintype V] [Fintype I]

theorem Maximal.scale {K : Mat V} {f g : V → ℝ} {s t : ℝ} (h : Maximal K f g s)
    (ht : 0 ≤ t) : Maximal (t • K) f g (t*s) := by
  refine ⟨h.1,h.2.1,?_,fun x y hx hy => ?_⟩
  · rw [vMul,abs_mul,abs_of_nonneg ht,h.2.2.1,mul_assoc]
  · rw [vMul,abs_mul,abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left (h.2.2.2 x y hx hy) ht

theorem Projection.scale {K Z : Mat V} {F : Set (Probe V)} (h : Projection K F Z)
    (t : ℝ) : Projection (t • K) F (t • Z) := by
  refine ⟨(space F).smul_mem _ h.1,fun p hp => ?_⟩
  rw [← smul_sub,vMul,h.2 p hp,mul_zero]

theorem Trace.scale {K Z : Mat V} {F : Set (Probe V)} {n : ℕ} {e m t : ℝ}
    (h : Trace K F Z n e m) (ht : 0 ≤ t) :
    Trace (t • K) F (t • Z) n (t^2*e) (t^2*m) := by
  induction h with
  | nil => rw [smul_zero,mul_zero]; exact Trace.nil
  | @more F X n e m prev p Y s best proj ih =>
    have h := ih.more p (t • Y) (t*s) (by rw [← smul_sub];exact best.scale ht) (proj.scale t)
    rw [← smul_sub,scale_sq,← mul_add] at h
    by_cases q : n = 0
    · simpa only [q,ite_true] using h
    · simp only [q,ite_false] at h ⊢
      rwa [mul_min_of_nonneg _ _ (sq_nonneg t)]

variable [Nonempty I] {d : ℝ} (B : Block I d)
def once (K : Mat V) := E (fun i => E (K i)) / 2
theorem edges : once (A B) = 1/4 := by simp only [once,regular,Ec]; norm_num
theorem allWeight (k : ℝ) : |once (k • J (Vert I))| = |k| / 2 := by
  have h : (k • J (Vert I)) = (fun _ _ => k) := by funext i j;simp [J,tile,unit]
  rw [h,once]
  simp [Ec,abs_div]

theorem strict_min (hd : 1 ≤ d) (hn : (Fintype.card I:ℝ) = d^2) :
    let U := left B
    let W := right B
    let s := top I
    let i := firstLow I
    let t := (8*d)⁻¹
    let Z := t • partP U W gain (4*d) s i
    let e := (4*d)^2 + 9*(Fintype.card I:ℝ)
    Trace (A B) (dict U W s) (Y B) (N I - 1) (t^2*e) (t^2*3) ∧
    Maximal (A B - Y B) (band (U.u i) 1) (band (W.u i) 1) (t*(1/2)) ∧
    Projection (A B) (insert (probe U W i 1) (dict U W s)) Z ∧
    sqNorm (Z - Y B) = t^2 * (1/3) ∧ t^2 * (1/3) < t^2 * 3 ∧
    Trace (A B) (insert (probe U W i 1) (dict U W s)) Z (N I)
      (t^2*(e+1/3)) (t^2*(1/3)) ∧
    Real.sqrt (t^2*(e+1/3)) ≤ 4 * once (A B) := by
  intro U W s i t Z P
  have hp : 0 < 8*d := by linarith
  have ht : 0 < t := inv_pos.mpr hp
  have id : t*(8*d) = 1 := inv_mul_cancel₀ hp.ne'
  obtain ⟨_,p,b,v,q,z⟩ := endgame B hd
  have h := p.scale ht.le
  have j := z.scale ht.le
  have k := b.scale ht.le
  have l := v.scale t
  rw [smul_sub] at k
  simp only [smul_smul,id,one_smul] at h j k l
  refine ⟨h,k,l,?_,mul_lt_mul_of_pos_left (by norm_num) (by positivity),j,?_⟩
  · unfold Z
    rw [show Y B = t • ((8*d) • Y B) by rw [smul_smul,id,one_smul]]
    rw [← smul_sub,scale_sq,q]
  · rw [edges,show (4:ℝ)*(1/4)=1 by norm_num,Real.sqrt_le_one]
    apply (mul_le_mul_of_nonneg_left (estimates hd hn).1 (sq_nonneg t)).trans_eq
    rw [← mul_pow,id,one_pow]

theorem error (hd : 1 ≤ d) (hn : (Fintype.card I:ℝ) = d^2)
    {f g : Vert I → ℝ} (hf : Indicator f) (hg : Indicator g) :
    Real.sqrt (N I) * |val (A B - Y B) f g| ≤ once (A B) := by
  have b := (strict_min B hd hn).2.1
  have r := greedy b hf hg
  rw [b.2.2.1,mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (mul_pos b.1.2 b.2.1.2)).ne'] at r
  have u (x : Vert I → ℝ) (hx : Indicator x) : E x ≤ 1 := by
    have q := Enn (f:=fun i => 1 - x i) (fun i => by rcases hx.1 i with h|h <;> simp [h])
    rwa [Es,Ec,sub_nonneg] at q
  have v : Real.sqrt (E f * E g) ≤ 1 := Real.sqrt_le_one.mpr
    ((mul_le_mul (u f hf) (u g hg) hg.2.le zero_le_one).trans_eq (by ring))
  have pos : 0 < d := by linarith
  have w := (div_le_iff₀ (Real.sqrt_pos.mpr (mul_pos hf.2 hg.2))).mp r
  have e := w.trans (mul_le_of_le_one_right (by positivity) v)
  rw [edges]
  apply (mul_le_mul_of_nonneg_left e (Real.sqrt_nonneg _)).trans
  rw [show (8*d)⁻¹*(1/2) = 1/(16*d) by field_simp;norm_num]
  exact (estimates hd hn).2

theorem diverges (M : ℝ) :
    ∃ (J' : Type) (_ : Fintype J') (_ : Nonempty J') (D : ℝ) (G : Block J' D),
      1 ≤ D ∧ (Fintype.card J':ℝ) = D^2 ∧
      (∃ k b e, comb (left G) (right G) (top J') k b e = Y G) ∧
      ∀ k b e, comb (left G) (right G) (top J') k b e = Y G →
        M * once (A G) < |once (k • J (Vert J'))| := by
  obtain ⟨L,f,n,z,G,h,t,e,q⟩ := unbounded (M/2)
  refine ⟨L,f,n,z,G,h,t,e,fun k b p eq => ?_⟩
  rw [edges,allWeight]
  linarith only [q k b p eq]

end Greedy
