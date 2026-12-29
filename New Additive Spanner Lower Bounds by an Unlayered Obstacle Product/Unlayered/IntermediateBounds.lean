import Unlayered.RoundDetours
import Unlayered.WalkProgram
namespace Unlayered.IntermediateBounds
open Grid Product SimpleGraph Annulus Finset
open scoped Classical
noncomputable section
variable {C : Config} {a : C.Demand} {g : ℕ} (M : C.MoveCosts a g)
  {u v : C.Node}

def links (C : Config) (L : C.Record) := (L.filter fun e => decide (∃ x ∈ e, ¬ C.Core x)).length

theorem quiet_links (hm : 0 < C.m) {p : C.product.Walk u v} {b : Bool}
    (h : C.Pieces a p b) (hb : b = false) :
    ∃ k, M.Good u v p.edges k ∧ links C p.edges = k*(C.m+1) := by
  have nilink {s t : C.Node} {A : C.Record} (hi : C.Internal s t A) : links C A = 0 := by
    obtain ⟨o,_,_,he,_⟩ := hi
    unfold links
    rw [List.filter_eq_nil_iff.mpr]
    · rfl
    · intro e h'
      simp only [decide_eq_true_eq]
      rintro ⟨x,hx,hn⟩
      exact hn ⟨o,he _ h' _ hx⟩
  induction h with
  | stop hu => exact ⟨0,M.stationary (C.inCopy_nil (C.mark_core hu)) hu,by simp [links]⟩
  | costly => contradiction
  | quiet h hp _ ih =>
    obtain ⟨k,hk,ek⟩ := ih hb
    rw [Walk.edges_append]
    have add (A B : C.Record) : links C (A++B) = links C A + links C B := by simp [links]
    rcases hp with hi|⟨b,i,hi,hs,he,L,B,he',ha,hb',hl⟩
    · exact ⟨0+k,M.append (M.stationary (C.inner_record hi) h.2.1) hk,by rw [add,nilink hi,ek,zero_add,zero_add]⟩
    · subst_vars
      have eq : links C B = C.m+1 := by
        unfold links
        rw [List.filter_eq_self.mpr,hl]
        intro e hem
        obtain ⟨z,hz⟩ := C.interior hm (show e ∈ C.chain b i by rw [← hb'];exact List.mem_toFinset.mpr hem)
        exact decide_eq_true ⟨_,hz,C.off_core⟩
      rw [he']
      exact ⟨1+k,M.append (M.forward (hs.mpr rfl) hi (C.inner_record ha) hb' hl) hk,
        by rw [add,add,nilink ha,eq,ek,zero_add,add_mul,one_mul]⟩

include M in
theorem quiet_totals (hm : 0 < C.m)
    (p : C.product.Walk (C.pair a).1 (C.pair a).2) (h : C.Pieces a p false) :
    let K := len C.ho a
    K*(C.m+1) ≤ links C p.edges ∧ K*len C.hi (C.label a) + links C p.edges ≤ p.length ∧
    (¬ C.Covered a p.edges → (K+1)*(C.m+1) ≤ links C p.edges) := by
  obtain ⟨k,hk,ek⟩ := quiet_links M hm h rfl
  have hs := hk.progress
  rw [M.start,sub_zero,show M.D (C.pair a).2 = len C.ho a * C.fee a from M.sep.total] at hs
  have hf : 0 < C.fee a := by unfold Config.fee; positivity
  have ht : len C.ho a ≤ k := by exact_mod_cast le_of_mul_le_mul_right hs hf
  have hh := hk.actual
  rw [show M.Φ (C.pair a).1 = M.Φ (C.pair a).2 by rfl,sub_self,add_zero,Walk.length_edges] at hh
  unfold Config.fee at hh
  have hu : k*(len C.hi (C.label a)+(C.m+1)) ≤ p.length := by exact_mod_cast hh
  dsimp only
  rw [ek]
  rw [mul_add] at hu
  refine ⟨?_,?_,?_⟩
  · exact Nat.mul_le_mul_right _ ht
  · exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ ht) _).trans hu
  · intro hn
    apply Nat.mul_le_mul_right
    exact lt_of_le_of_ne ht fun he => hn (hk.aligned (by rw [M.start,sub_zero,← he];exact M.sep.total)
      0 ⟨Nat.zero_le _,C.in_copy ..⟩).2

theorem zigzag_chord {t ψ : ℝ} {p q : Point} (ht : 0 < t)
    (hp : Suitable t p) (hq : Suitable t q) (h : |angle p - angle q| ≤ ψ) :
    length (p-q) ≤ 1/t + ψ*t^3 := by
  have hψ := (abs_nonneg _).trans h
  have a : 0 ≤ length p := Real.sqrt_nonneg _
  have b : 0 ≤ length q := Real.sqrt_nonneg _
  have hd : |length p-length q| ≤ 1/t :=
    abs_le.mpr ⟨by linarith [hp.inner,hq.outer],by linarith [hq.inner,hp.outer]⟩
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at hsq
  have hc := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hc
  have hl : 2*(1-Real.cos (angle p-angle q)) ≤ ψ^2 := by
    linarith only [hc, Real.one_sub_sq_div_two_le_cos (x := angle p-angle q)]
  have hl' := mul_le_mul_of_nonneg_left hl (mul_nonneg a b)
  have hu := mul_le_mul_of_nonneg_right (mul_le_mul hp.outer hq.outer b (by positivity)) (sq_nonneg ψ)
  have he : length (p-q)^2 = (length p-length q)^2 +
      length p * length q * (2*(1-Real.cos (angle p-angle q))) := by
    have hx := cosine hp hq
    rw [Outer.dot] at hx
    rw [sq_length,sub_sq,sq_length,sq_length]
    simp only [Prod.fst_sub,Prod.snd_sub,Int.cast_sub]
    push_cast at hx
    linarith only [hx]
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [he,hl',hu,hsq,show 0 ≤ (1/t)*(ψ*t^3) by positivity]

theorem cancel_pair {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L) (i : ℝ) :
    ∃ r l : ℝ, 0 ≤ r ∧ 0 ≤ l ∧ (r = 0 ∨ l = 0) ∧ r-l = R-L ∧
      -i*R+(i-1)*L ≤ -i*r+(i-1)*l := by
  rcases le_total R L with h|h
  · exact ⟨0,L-R,le_rfl,by linarith,.inl rfl,by ring,by linarith⟩
  · exact ⟨R-L,0,by linarith,le_rfl,.inr rfl,by ring,by linarith⟩

theorem compress_second {r c i : ℤ} (hr : 2*c ≤ r) (hi : Inner.Valid c i)
    (w : ℤ → ℝ) (hw : ∀ j ∈ LP.indices c, 0 ≤ w j) :
    let X := fun j => (LP.qx r c i (false,j) : ℝ)
    let Y := fun j => (LP.qy c i (false,j) : ℝ)
    ∃ z : ℝ, 0 ≤ z ∧ LP.dot (LP.indices c) w X = z*X c ∧
      LP.dot (LP.indices c) w Y ≤ z*Y c := by
  intro X Y
  have hc : Inner.Valid c c := ⟨hi.1.trans hi.2,le_rfl⟩
  have hx (j : ℤ) (hj : Inner.Valid c j) : X c ≤ X j ∧ X j < 0 := by
    have := hj.2
    have := hj.1
    have := hi.1
    simp only [X,LP.qx,Bool.false_eq_true,ite_false]
    exact_mod_cast (show LP.qx r c i (false,c) ≤ LP.qx r c i (false,j) ∧ LP.qx r c i (false,j) < 0 by
      simp only [LP.qx,Bool.false_eq_true,ite_false,Inner.X];omega)
  have hy (j : ℤ) (hj : Inner.Valid c j) : Y j ≤ Y c ∧ Y c ≤ 0 := by
    have h : Inner.Y c c ≤ Inner.Y c j := by nlinarith [Inner.twiceY c c,Inner.twiceY c j,hj.1,hj.2]
    simp only [Y,LP.qy,Bool.false_eq_true,ite_false]
    push_cast
    constructor <;> linarith [show (Inner.Y c c : ℝ) ≤ Inner.Y c j by exact_mod_cast h,
      show (0:ℝ) ≤ Inner.Y c c by exact_mod_cast (Inner.Y_bounds hc).1,
      show (0:ℝ) ≤ Inner.Y c i by exact_mod_cast (Inner.Y_bounds hi).1]
  have hn := (hx c hc).2
  have hb : LP.dot (LP.indices c) w X ≤ 0 :=
    sum_nonpos fun j hj => mul_nonpos_of_nonneg_of_nonpos (hw j hj) (hx j (mem_Icc.mp hj)).2.le
  refine ⟨LP.dot (LP.indices c) w X / X c, div_nonneg_of_nonpos hb hn.le,
    (div_mul_cancel₀ _ hn.ne).symm,?_⟩
  rw [div_mul_eq_mul_div,le_div_iff_of_neg hn,LP.dot,LP.dot,sum_mul,sum_mul]
  apply sum_le_sum
  intro j hj
  have hj' : Inner.Valid c j := mem_Icc.mp hj
  rw [mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (hw j hj)
  exact (mul_le_mul_of_nonpos_right (hx j hj').1 (hy j hj').2).trans
    (by rw [mul_comm];exact mul_le_mul_of_nonpos_right (hy j hj').1 hn.le)
end
end Unlayered.IntermediateBounds
