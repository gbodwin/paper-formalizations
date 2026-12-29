import GraphRegularity.LooplessScale
noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace GraphRegularity.Cube
variable {k : ℕ} {t : ℝ}

def band (k : ℕ) (t : ℝ) : Mat (V k) :=
  fun p => if 3 ≤ t * dot p.1 p.2 ∧ t * dot p.1 p.2 ≤ 12 then 1 else 0

theorem band01 (p : V k × V k) : band k t p = 0 ∨ band k t p = 1 := by
  unfold band
  split <;> simp

theorem band_symm (p : V k × V k) : band k t p.swap = band k t p := by
  have e : dot p.2 p.1 = dot p.1 p.2 := by simp [dot,mul_comm]
  simp [band,e]

def bandGraph (k : ℕ) (t : ℝ) : Graph (V k) where
  node := fun _ => 1
  edge := band k t
  positive _ := zero_lt_one
  nonneg p := by rcases band01 (t := t) p with e|e <;> simp [e]
  symm := band_symm

theorem band_eq : (bandGraph k t).adj = band k t := by
  ext p
  simp [bandGraph,Graph.adj,full]

theorem dot_self (x : V k) : dot x x = k := by simp [dot,← sq,bit_sq]

def changeSign (x z : V k) : Equiv.Perm (V k) where
  toFun y i := if x i = z i then y i else !(y i)
  invFun y i := if x i = z i then y i else !(y i)
  left_inv y := by funext i; by_cases h : x i = z i <;> simp [h]
  right_inv y := by funext i; by_cases h : x i = z i <;> simp [h]

theorem regular_band (x z : V k) : degree (band k t) x = degree (band k t) z := by
  apply Fintype.sum_equiv (changeSign x z)
  intro y
  have e : dot x y = dot z (changeSign x z y) := by
    apply sum_congr rfl
    intro i _
    cases h : x i <;> cases j : z i <;> cases u : y i <;> simp [bit,sgn,changeSign,h,j,u]
  simp [band,e]

theorem band_bdd : Bounded (band k t) (N k) := by
  refine ⟨(bandGraph k t).nonneg,band_symm,fun i => ?_⟩
  apply le_trans (b := ∑ _ : V k, (1:ℝ))
  · apply sum_le_sum
    intro y _
    rcases band01 (t := t) (i,y) with e|e <;> simp [e]
  simp [N]

theorem band_upper : total (band k t) ≤ N k^2 := by
  rw [total,Fintype.sum_prod_type]
  refine le_trans (sum_le_sum (s := univ) (fun i _ => (band_bdd (t := t)).2.2 i)) ?_
  rw [sum_const,card_univ,nsmul_eq_mul,sq]
  exact le_rfl

theorem moment1 (he : (k:ℝ)*t^2 = 4) (x : V k) :
    ∑ y, noise k t (x,y) * (t * dot x y) = 4*N k := by
  have hb (i : Fin k) :
      ∑ y, noise k t (x,y)*(t*(bit i x * bit i y)) = N k*t^2 := by
    simp_rw [← mul_assoc t,mul_left_comm (noise k t _) (t * bit i x),← mul_sum,noise_bit]
    rw [mul_left_comm,← sq,mul_pow,bit_sq,mul_one]
  simp only [dot,mul_sum]
  rw [sum_comm]
  simp only [hb,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [mul_left_comm,he,mul_comm]

theorem moment2 (he : (k:ℝ)*t^2 = 4) (x : V k) :
    ∑ y, noise k t (x,y) * (t * dot x y)^2 ≤ 20*N k := by
  have hx (y) : test (feat x) y = dot x y ^ 2 - k := by
    rw [← feat_dot,real_inner_comm]
    simp [PiLp.inner_apply,feat,test]
  have h := noise_test t x (feat x)
  simp_rw [hx,dot_self,mul_sub] at h
  rw [sum_sub_distrib,← sum_mul,noise_deg] at h
  simp_rw [mul_pow,mul_left_comm (noise k t _) (t^2),← mul_sum]
  have hn := npos k
  linarith only [congrArg (fun v : ℝ => t^2*v) h,
    congrArg (fun v : ℝ => N k*v) he,congrArg (fun v : ℝ => N k*v^2) he,
    show 0 ≤ N k*t^4*k by positivity]

end GraphRegularity.Cube
