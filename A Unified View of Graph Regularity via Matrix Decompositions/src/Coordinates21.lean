import Graph21
noncomputable section
open scoped Classical
open Finset
namespace Greedy
variable {V I : Type} [Fintype V] [Fintype I]

variable (U W : Family I V) (s : Finset I)
def comb (c : ℝ) (b e : I → ℝ) :=
  c • J V + ∑ i ∈ s, (b i • cut U W i 1 + e i • cut U W i (-1))

omit [Fintype I] in
theorem coords (a : I → ℝ) (c : ℝ) :
    doneP U W a c s =
    comb U W s (c - ∑ i ∈ s, a i) (fun i => 2*a i) (fun i => 2*a i) := by
  unfold doneP comb
  simp_rw [pairIdentity U W,smul_sub,smul_add,smul_smul,mul_comm _ (2:ℝ)]
  rw [sum_sub_distrib,← sum_smul,sub_smul]
  abel

omit [Fintype I] in
theorem bd (i j : I) (a : ℝ) :
    dot (band (U.u i) a) (U.u j) = if i=j then a/2 else 0 := by
  rw [via_band,zeroMean,U.orth]
  split <;> ring

omit [Fintype I] in
theorem isolate (c : ℝ) (b e : I → ℝ) (j : I) (hj : j ∈ s) :
    val (comb U W s c b e) (U.u j) (W.u j) = (b j + e j)/4 := by
  simp only [comb,vAdd,vMul,vJ,zeroMean,vSum,cut,vTile,bd,mul_zero,zero_add]
  rw [sum_eq_single_of_mem j hj]
  · simp only [ite_true]; ring
  · intro i _ h
    simp [h]

variable [Nonempty V]
omit [Fintype I] in
theorem constant (c : ℝ) (b e : I → ℝ) :
    val (comb U W s c b e) (unit V) (unit V) = c + ∑ i ∈ s, (b i + e i)/4 := by
  have h (F : Family I V) (i : I) (t : ℝ) : dot (band (F.u i) t) (unit V) = 1/2 := by
    simp [dot,unit,band_mean]
  simp only [comb,vAdd,vMul,vJ,vSum,cut,vTile,h,show E (unit V) = 1 from Ec 1,mul_one]
  apply congrArg (c+·)
  apply sum_congr rfl
  intro i _
  ring

omit [Fintype I] in
theorem forced (c k : ℝ) (b e b' e' : I → ℝ)
    (eq : comb U W s c b e = comb U W s k b' e') : c = k := by
  have t := constant U W s c b e
  rw [eq,constant] at t
  have h (i) (hi : i ∈ s) : (b i + e i)/4 = (b' i + e' i)/4 := by
    rw [← isolate U W s c b e i hi,eq,isolate U W s _ _ _ _ hi]
  rw [sum_congr rfl h] at t
  exact (add_right_cancel t).symm

variable {d : ℝ} (B : Block I d)
theorem coeff [Nonempty I] (hd : 0 < d) (hn : (Fintype.card I:ℝ) = d^2) (k : ℝ) (b e : I × T → ℝ)
    (h : comb (left B) (right B) (top I) k b e = Y B) :
    k = 1/2 - 3*d/8 := by
  have eq := projected B
  rw [coords,← h] at eq
  have mult : (8*d) • comb (left B) (right B) (top I) k b e =
      comb (left B) (right B) (top I) (8*d*k) (fun i => 8*d*b i) (fun i => 8*d*e i) := by
    simp only [comb,smul_add,smul_smul,Finset.smul_sum]
  rw [mult] at eq
  have z := forced _ _ _ _ _ _ _ _ _ eq
  have a : ∑ i ∈ top I, gain i = d^2 * 3 := by
    rw [sum_congr rfl (g:=fun _ => (3:ℝ)) (by
      intro i hi; simp [gain,weight,(top_mem _).mp hi]),sum_const,top_card,nsmul_eq_mul,hn]
  rw [a] at z
  apply mul_left_cancel₀ hd.ne'
  linarith only [z]

def row (p : Bool × I) (x : Vert I) : ℝ := if (x.1,x.2.1) = p then 1 else 0
def side (p : Bool × I) (y : Vert I) : ℝ :=
  if sgn p.1 * sgn y.1 * B.H p.2 y.2.1 = 1 then 1 else 0

theorem alternate :
    Y B = (1/8:ℝ) • J (Vert I) +
      ∑ p : Bool × I, (3/4:ℝ) • tile (row p) (side B p) := by
  funext x y
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,tile,J,unit]
  rw [sum_eq_single_of_mem (x.1,x.2.1) (mem_univ _)]
  · change 1/2 + 3/8*key B x y = _ + 3/4 * (row _ x * (if key B x y = 1 then 1 else 0))
    rcases key_sign B x y with e|e <;> norm_num [row,e]
  · intro p _ hp
    simp [row,Ne.symm hp]
end Greedy
