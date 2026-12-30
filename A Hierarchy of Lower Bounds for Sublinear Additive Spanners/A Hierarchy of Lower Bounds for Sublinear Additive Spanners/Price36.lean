import Variable36
set_option autoImplicit false
open Hierarchy Hierarchy.Upper
noncomputable section
namespace Adaptive36
variable {V : Type} {G S : Graph V} {K i p I l : ℕ}

def gain (K : ℕ) : ℝ := 3+64/(K:ℝ)

theorem step (hk : 32 ≤ K) (st : State K i p I) (hl : l = 2 ∨ l = 4)
    (h : (I:ℝ)+6*2^i ≤ 7*gain K^i) :
    (↑(l*p+3*I+margin 2 (i+1):ℕ):ℝ)+6*2^(i+1) ≤ 7*gain K^(i+1) := by
  have kp : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have g : 0 ≤ gain K := by unfold gain;positivity
  have x : (p:ℝ) ≤ 2^i+16*I/K := by
    have u := (Nat.cast_le (α := ℝ)).mpr st.price
    push_cast at u
    rw [← sub_le_iff_le_add',le_div_iff₀ kp]
    linarith
  have lp : (↑(l*p:ℕ):ℝ) ≤ 4*p := by
    exact_mod_cast Nat.mul_le_mul_right p (show l ≤ 4 by omega)
  have m : (margin 2 (i+1):ℝ) ≤ 2 := by unfold margin;split <;> norm_num
  push_cast at lp ⊢
  rw [pow_succ,pow_succ,← mul_assoc 7]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h g)
  unfold gain
  have u : (1:ℝ) ≤ 2^i := one_le_pow₀ (by norm_num)
  have z : (0:ℝ) ≤ 2^i/(K:ℝ) := by positivity
  simp only [div_eq_mul_inv] at x z ⊢
  linarith only [x,lp,m,u,z]

theorem blocks (T : Frame G S K) (hk : 32 ≤ K) (i : ℕ) (hi : i ≤ K) :
    ∃ p I, State K i p I ∧ (I:ℝ)+6*2^i ≤ 7*gain K^i ∧
      Local G S (T.centers (i+1)) p (K*p) I := by
  induction i with
  | zero =>
    refine ⟨1,1,⟨by decide,by decide,by simp [incl,incomplete],by omega,by simp⟩,
      by norm_num,?_⟩
    intro x y n w hn
    exact (T.base _ _ _ w hn).imp_left fun r => r.weaken (by omega)
  | succ i ih =>
    obtain ⟨p,I,s,h,f⟩ := ih (by omega)
    obtain ⟨l,a,b⟩ := select hk s
    exact ⟨_,_,b,step hk s a h,extend T hi s f a⟩

theorem small (i : ℕ) : (i:ℝ)*2^i ≤ 2*3^i := by
  induction i with
  | zero => norm_num
  | succ i ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ]
    linarith only [ih,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 3) i]

theorem price (T : Frame G S K) (hk : 32 ≤ K) :
    ∃ c, Affine G S 1 K c ∧ (c:ℝ) ≤ 114*gain K^K := by
  obtain ⟨p,I,s,h,f⟩ := blocks T hk K le_rfl
  have w (x y : V) (n : ℕ) (a : Walk G.adj x y n) (b : n ≤ p) :
      Near S x y (n+K*p) := by
    rcases f x y n a b with r|⟨⟨u,e,_⟩,_⟩
    · exact r
    rw [T.top] at e
    contradiction
  refine ⟨K*p,concat s.pos (fun x y a => ⟨_,w x y _ a le_rfl,by simp⟩)
    (fun x y n a b => ⟨_,w x y n a b,by simp⟩),?_⟩
  have q := (Nat.cast_le (α := ℝ)).mpr s.price
  push_cast at q ⊢
  have a : (3:ℝ) ≤ gain K := by unfold gain;exact le_add_of_nonneg_right (by positivity)
  linarith only [q,h,small K,pow_le_pow_left₀ (by norm_num) a K,
    show (0:ℝ) ≤ 2^K by positivity]

end Adaptive36
end
