import Trace21
noncomputable section
open scoped Classical
open Finset
namespace Greedy
variable {V I : Type} [Fintype V] [Fintype I]

variable [Nonempty I] {d : ℝ} (B : Block I d)
def N (I : Type) [Fintype I] := 2*Fintype.card I + 2
def firstLow (I : Type) [Nonempty I] : I × T := (Classical.arbitrary I,((true,false),false))

omit [Nonempty I] in
theorem lowScore (i : I × T) (h : i ∉ top I) : gain i = 1 := by
  have g := mt (top_mem i).mpr h
  simp [gain,weight,g]
omit [Nonempty I] in
theorem highScore (i : I × T) (h : i ∈ top I) : gain i = 3 := by
  simp [gain,weight,(top_mem i).mp h]

theorem endgame (hd : 1 ≤ d) :
    let U := left B
    let W := right B
    let L := (8*d) • A B
    let s := top I
    let i := firstLow I
    let Z := partP U W gain (4*d) s i
    let P := (8*d) • Y B
    let e := (4*d)^2 + 9*(Fintype.card I:ℝ)
    i ∉ s ∧
    Trace L (dict U W s) P (N I - 1) e 3 ∧
    Maximal (L-P) (band (U.u i) 1) (band (W.u i) 1) (1/2) ∧
    Projection L (insert (probe U W i 1) (dict U W s)) Z ∧
    sqNorm (Z-P) = 1/3 ∧
    Trace L (insert (probe U W i 1) (dict U W s)) Z (N I) (e+1/3) (1/3) := by
  intro U W L s i Z P e
  have hb (j : I × T) : |gain j| ≤ 3 := by unfold gain weight; split <;> norm_num
  have hs : s.card = Fintype.card I := top_card
  have hr := run U W gain (4*d) s (by linarith) hb (fun j h => highScore j h)
  rw [hs,ite_eq_right (Fintype.card_pos.ne'),show 1+2*Fintype.card I = N I - 1 by unfold N;omega] at hr
  have hi : i ∉ s := by rw [show s = top I from rfl,top_mem];simp [i,firstLow,z8,z4]
  have z := lowScore _ hi
  have hn : ∀ j ∉ s, |gain j| ≤ gain i := by
    intro j hj
    rw [z,lowScore j hj]
    norm_num
  have b := (choosePair U W gain (4*d) s i hi (by rw [z];norm_num) hn).1
  have p := part_proj U W gain (4*d) s i hi
  have t := hr.more (probe U W i 1) _ _ b p
  have q := step1 U W gain (4*d) s i
  have hL : input U W gain (4*d) = L := target B
  have hP : doneP U W gain (4*d) s = P := projected B
  rw [z,hP] at q
  rw [hL,hP] at hr
  rw [hL] at p
  rw [hL,hP,z] at b
  rw [hL,hP,q,ite_eq_right (by unfold N;omega),show N I - 1 + 1 = N I by unfold N;omega] at t
  norm_num at q t
  exact ⟨hi,hr,b,p,q,t⟩

theorem regular (x : Vert I) : E (A B x) = 1/2 := by
  have id (y : I × T) : A B x (true,y) + A B x (false,y) = 1 := by
    simp only [A,key,sgn,ite_true,Bool.false_eq_true,ite_false]
    ring
  rw [E,Fintype.sum_prod_type,Fintype.sum_bool,← sum_add_distrib]
  rw [sum_congr rfl (fun i _ => id i)]
  have hn : (Fintype.card (I × T):ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  rw [sum_const,card_univ,nsmul_eq_mul,show Fintype.card (Vert I) = 2 * Fintype.card (I × T) by unfold Vert;rw [Fintype.card_prod,Fintype.card_bool]]
  push_cast
  field_simp

theorem close (hd : 1 ≤ d) {f g : Vert I → ℝ} (hf : Test f) (hg : Test g) :
    |val (A B - Y B) f g| ≤ 1/(16*d) := by
  have hp : 0 < d := by linarith
  have k := (endgame B hd).2.2.1.2.2.2 _ _ hf hg
  rw [← smul_sub,vMul,abs_mul,abs_of_pos (by positivity : 0 < 8*d)] at k
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [k]

omit [Nonempty I] in
theorem canonical (hd : 1 ≤ d) : ∃ k b e, comb (left B) (right B) (top I) k b e = Y B := by
  have t := projected B
  rw [coords] at t
  have hn : 8*d ≠ 0 := by linarith
  refine ⟨(8*d)⁻¹ * (4*d - ∑ i ∈ top I, gain i),fun i => (8*d)⁻¹ * (2 * gain i),
    fun i => (8*d)⁻¹ * (2 * gain i),?_⟩
  have q := congrArg (fun m : Mat (Vert I) => (8*d)⁻¹ • m) t
  simp only [comb,smul_add,smul_smul,Finset.smul_sum,inv_mul_cancel₀ hn,one_smul] at q
  exact q

omit [Nonempty I] in
theorem estimates (hd : 1 ≤ d) (hn : (Fintype.card I:ℝ) = d^2) :
    ((4*d)^2 + 9*(Fintype.card I:ℝ) + 1/3 ≤ (8*d)^2) ∧
    Real.sqrt (N I) * (1/(16*d)) ≤ 1/4 := by
  rw [hn,N]
  push_cast
  rw [hn]
  constructor
  · nlinarith
  · have hp : 0 < d := by linarith
    rw [← mul_div_assoc,le_div_iff₀ (by norm_num)]
    field_simp
    nlinarith [show Real.sqrt (2*(d^2+1)) ≤ 4*d from by
      apply le_of_sq_le_sq _ (by positivity)
      rw [Real.sq_sqrt (by positivity)]
      nlinarith]

theorem unbounded (M : ℝ) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (D : ℝ) (G : Block J D),
      1 ≤ D ∧ (Fintype.card J:ℝ) = D^2 ∧
      (∃ k b e, comb (left G) (right G) (top J) k b e = Y G) ∧
      ∀ k b e, comb (left G) (right G) (top J) k b e = Y G → M < |k| := by
  obtain ⟨n,hn⟩ := exists_nat_gt (8*(M+1))
  obtain ⟨J,fin,ne,h,⟨G⟩⟩ := blocks n
  have hd : (1:ℝ) ≤ 2^(n+1) := one_le_pow₀ (by norm_num)
  have hc : (Fintype.card J:ℝ) = (2^(n+1):ℝ)^2 := by
    rw [h]
    push_cast
    rw [← pow_mul,mul_comm, pow_mul]
    norm_num
  refine ⟨J,fin,ne,_,G,hd,hc,canonical G hd,fun k b e hk => ?_⟩
  have hp : (n:ℝ) < 2^(n+1) := by exact_mod_cast (Nat.lt_succ_self n).trans (Nat.lt_two_pow_self)
  rw [coeff G (by linarith) hc k b e hk]
  exact lt_of_lt_of_le (by linarith only [hn,hp]) (neg_le_abs _)
end Greedy
