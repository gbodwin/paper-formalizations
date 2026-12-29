import GraphRegularity.LinearLP
import GraphRegularity.Search

/- Reconstructed from the CP29 mathematical note. Reuse CP12's layer identities. -/
open Finset
namespace GraphRegularity.PositiveSelector
open Layers Appendix
variable {n : ℕ}
abbrev V (n : ℕ) := Fin n
abbrev QMat (n : ℕ) := V n × V n → ℚ
abbrev Pair (n : ℕ) := Cut (V n)

structure Guess (n : ℕ) where
  a : ℕ
  b : ℕ
  i : V n
  j : V n

structure Point (n : ℕ) where
  x : V n → ℚ
  y : V n → ℚ
  z : QMat n

def Feas (d : V n → ℕ) (g : Guess n) (P : Point n) : Prop :=
  (∀ i, 0 ≤ P.x i ∧ P.x i ≤ 1) ∧ (∀ j, 0 ≤ P.y j ∧ P.y j ≤ 1) ∧
  (∑ i, (d i : ℚ) * P.x i) = g.a ∧ (∑ i, (d i : ℚ) * P.y i) = g.b ∧
  P.x g.i = 1 ∧ P.y g.j = 1 ∧
  ∀ p, 0 ≤ P.z p ∧ P.z p ≤ P.x p.1 ∧ P.z p ≤ P.y p.2

def value (A : QMat n) (P : Point n) := ∑ p, A p * P.z p
abbrev Solver (n : ℕ) := QMat n → (V n → ℕ) → Guess n → Option (Point n)

def solvesLP (solve : Solver n) (A : QMat n) (d : V n → ℕ) : Prop :=
  ∀ g P, Feas d g P → ∃ Q, solve A d g = some Q ∧ Feas d g Q ∧ value A P ≤ value A Q

def volN (d : V n → ℕ) (S : V n → Bool) : ℕ := ∑ i, if S i then d i else 0
def indicator (C : Pair n) : Point n :=
  ⟨fun i => if C.1 i then 1 else 0,fun i => if C.2 i then 1 else 0,
    fun p => if inside C p then 1 else 0⟩

theorem witness_ok (d : V n → ℕ) (C : Pair n) {i j : V n}
    (hi : C.1 i) (hj : C.2 j) :
    Feas d ⟨volN d C.1, volN d C.2,i,j⟩ (indicator C) := by
  refine ⟨fun k => ?_, fun k => ?_, ?_, ?_, ?_, ?_, fun p => ?_⟩
  · cases h : C.1 k <;> simp [indicator,h]
  · cases h : C.2 k <;> simp [indicator,h]
  · simp [volN,indicator,mul_ite]
  · simp [volN,indicator,mul_ite]
  · simp [indicator,hi]
  · simp [indicator,hj]
  · cases h : C.1 p.1 <;> cases h' : C.2 p.2 <;> simp [indicator,inside,h,h']

theorem witness_value (A : QMat n) (C : Pair n) :
    value A (indicator C) = Search.num A C := by
  simp [value,indicator,Search.num,mul_ite]

noncomputable def liftQ (x : V n → ℚ) : V n → ℝ := fun i => x i
noncomputable def costs (d : V n → ℕ) : V n → ℝ := fun i => d i
noncomputable def matrix (A : QMat n) : Mat (V n) := fun p => A p

theorem vol_eq (d : V n → ℕ) (S : V n → Bool) :
    vol (costs d) S = (volN d S : ℝ) := by simp [vol,costs,volN]

theorem rect_eq (A : QMat n) (C : Pair n) :
    rect (matrix A) C = (Search.num A C : ℝ) := by
  simp [rect,matrix,Search.num,apply_ite Rat.cast]

theorem roundLP {A : QMat n} {d : V n → ℕ} {g : Guess n} {Q : Point n} {C : Pair n}
    (ha : ∀ p, 0 ≤ A p) (hq : Feas d g Q)
    (hi : 0 < d g.i) (hj : 0 < d g.j)
    (hu : volN d C.1 = g.a) (hv : volN d C.2 = g.b)
    (hp : 0 < g.a) (hr : 0 < g.b) (hm : Search.num A C ≤ value A Q) :
    ∃ t ∈ levels (liftQ Q.x) (liftQ Q.y),
      let D := (threshold (liftQ Q.x) t,threshold (liftQ Q.y) t)
      0 < volN d D.1 ∧ 0 < volN d D.2 ∧
      ratio (matrix A) (costs d) C ≤ ratio (matrix A) (costs d) D := by
  classical
  obtain ⟨hx,hy,hxv,hyv,hxi,hyj,hz⟩ := hq
  let x := liftQ Q.x
  let y := liftQ Q.y
  let a : ℝ := g.a
  let b : ℝ := g.b
  let M := rect (matrix A) C
  let F := levels x y
  let D (t : ℝ) : Pair n := (threshold x t,threshold y t)
  have ap : 0 < a := Nat.cast_pos.mpr hp
  have bp : 0 < b := Nat.cast_pos.mpr hr
  have an (p) : 0 ≤ matrix A p := by unfold matrix; exact_mod_cast ha p
  have nn : 0 ≤ M := by
    apply sum_nonneg
    intro p _
    split <;> simp [an]
  have xi : x g.i = 1 := by simp [x,liftQ,hxi]
  have yj : y g.j = 1 := by simp [y,liftQ,hyj]
  have ux (i) : 0 ≤ x i ∧ x i ≤ 1 := by unfold x liftQ; exact_mod_cast hx i
  have uy (i) : 0 ≤ y i ∧ y i ≤ 1 := by unfold y liftQ; exact_mod_cast hy i
  obtain ⟨w,hw,hx',hy'⟩ := layer_data x y (fun i => (ux i).1) (fun i => (uy i).1)
  have hf : F.Nonempty := ⟨1,mem_filter.mpr ⟨mem_union.mpr
    (.inl (mem_image.mpr ⟨_,mem_univ _,xi⟩)),zero_lt_one⟩⟩
  have dx : ∑ t ∈ F, w t * vol (costs d) (D t).1 = a := by
    rw [integrate_vol F w (costs d) x hx']
    simpa [costs,x,liftQ,a] using congrArg (fun z : ℚ => (z : ℝ)) hxv
  have dy : ∑ t ∈ F, w t * vol (costs d) (D t).2 = b := by
    rw [integrate_vol F w (costs d) y hy']
    simpa [costs,y,liftQ,b] using congrArg (fun z : ℚ => (z : ℝ)) hyv
  have gain : M ≤ ∑ t ∈ F, w t * rect (matrix A) (D t) := by
    rw [integrate_rect F w (matrix A) x y hx' hy']
    apply le_trans (b := (value A Q : ℝ))
    · rw [show M = _ from rect_eq A C]
      exact_mod_cast hm
    simp only [value,Rat.cast_sum,Rat.cast_mul]
    apply sum_le_sum
    intro p _
    apply mul_le_mul_of_nonneg_left _ (an p)
    unfold x y liftQ
    exact le_min (by exact_mod_cast (hz p).2.1) (by exact_mod_cast (hz p).2.2)
  have hit : ∃ t ∈ F, M * den (costs d) a b (D t) ≤ 2*a*b * rect (matrix A) (D t) := by
    by_contra! bad
    have h := sum_lt_sum_of_nonempty hf fun t ht =>
      mul_lt_mul_of_pos_left (bad t ht) (hw t ht)
    simp only [den,mul_add,sum_add_distrib] at h
    simp_rw [mul_left_comm (w _) (2*a*b),mul_left_comm (w _) M,
      mul_left_comm (w _) b,mul_left_comm (w _) a,← mul_sum,dx,dy] at h
    nlinarith only [h,mul_le_mul_of_nonneg_left gain (show 0 ≤ 2*a*b by positivity)]
  obtain ⟨t,ht,better⟩ := hit
  have top : t ≤ 1 := by
    rcases mem_union.mp (mem_filter.mp ht).1 with h|h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact (ux i).2
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact (uy i).2
  have dn (i) : 0 ≤ costs d i := Nat.cast_nonneg _
  have u : 0 < vol (costs d) (D t).1 := positive _ x dn top ⟨g.i,Nat.cast_pos.mpr hi,xi⟩
  have v : 0 < vol (costs d) (D t).2 := positive _ y dn top ⟨g.j,Nat.cast_pos.mpr hj,yj⟩
  refine ⟨t,ht,?_,?_,?_⟩
  · rw [vol_eq] at u
    exact_mod_cast u
  · rw [vol_eq] at v
    exact_mod_cast v
  have eq : vol (costs d) C.1 = a := by rw [vol_eq,hu]
  have eq' : vol (costs d) C.2 = b := by rw [vol_eq,hv]
  rw [ratio,ratio,eq,eq',div_le_div_iff₀ (Real.sqrt_pos.mpr (mul_pos ap bp))
    (Real.sqrt_pos.mpr (mul_pos u v))]
  apply le_of_mul_le_mul_left _ (show 0 < 2*Real.sqrt (a*b) by positivity)
  calc
    _ = M * (2 * Real.sqrt (a*b) * Real.sqrt (vol (costs d) (D t).1 * vol (costs d) (D t).2)) := by
      change 2 * _ * (M * Real.sqrt (vol (costs d) (D t).1 * vol (costs d) (D t).2)) = _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (amgm ap bp u v) nn
    _ ≤ _ := better
    _ = 2 * Real.sqrt (a*b) * (rect (matrix A) (D t) * Real.sqrt (a*b)) := by
      rw [show 2 * Real.sqrt (a*b) * (rect (matrix A) (D t) * Real.sqrt (a*b)) =
          2 * (Real.sqrt (a*b))^2 * rect (matrix A) (D t) by ring, Real.sq_sqrt (mul_pos ap bp).le]
      ring

end GraphRegularity.PositiveSelector
