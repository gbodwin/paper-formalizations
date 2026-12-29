import GraphRegularity.Short
noncomputable section
open scoped Classical RealInnerProductSpace
open Finset
namespace GraphRegularity.Oracle
variable {V L : Type} [Fintype V] [Fintype L]

def restrict (f : V → L) (b : L × L) (C : Cut V) : Cut V :=
  (fun i => decide (f i = b.1) && C.1 i,fun j => decide (f j = b.2) && C.2 j)

def mask (f : V → L) (b : L × L) (R : Mat V) : Mat V :=
  fun p => if block f p = b then R p else 0

def queries (find : Mat V → Cut V) (R : Mat V) (f : V → L) (b : L × L) : Cut V :=
  restrict f b (find (mask f b R))

omit [Fintype V] [Fintype L] in
theorem legal (find : Mat V → Cut V) (R : Mat V) (f : V → L) :
    Within f (queries find R f) := by
  intro b p h
  simp [queries,restrict,inside] at h
  exact Prod.ext h.1.1 h.2.1

omit [Fintype L] in
theorem mask_rect (f : V → L) (b : L × L) (R : Mat V) (C : Cut V) :
    rect (mask f b R) C = rect R (restrict f b C) := by
  rcases b with ⟨b1,b2⟩
  apply sum_congr rfl
  intro p _
  by_cases h : f p.1 = b1 <;> by_cases g : f p.2 = b2 <;>
    simp [inside,mask,restrict,block,h,g]

theorem found {find : Mat V → Cut V} {K : ℝ} (oracle : Guarantee find K)
    (R : Mat V) (f : V → L) {C : L × L → Cut V} (hc : Within f C) :
    tests R C ≤ K * tests R (queries find R f) := by
  unfold tests
  rw [mul_sum]
  apply sum_le_sum
  intro b _
  have he : rect (mask f b R) (C b) = rect R (C b) := by
    apply sum_congr rfl
    intro p _
    by_cases hp : inside (C b) p
    · have hb : block f p = b := hc b p hp
      simp [hp,mask,hb]
    · simp [hp]
  have h := oracle (mask f b R) (C b)
  rw [he,mask_rect] at h
  exact h

def sign (t : ℝ) : ℝ := if 0 ≤ t then 1 else -1

def direction (d : V → ℝ) (R : Mat V) (C : L × L → Cut V) : Vec (V × V) :=
  ∑ b, sign (rect R (C b)) • atom d (C b)

theorem direction_entry {f : V → L} {C : L × L → Cut V}
    (hc : Within f C) (d : V → ℝ) (R : Mat V) (p : V × V) :
    direction d R C p = sign (rect R (C (block f p))) * atom d (C (block f p)) p := by
  let ev := PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : V × V => ℝ) p
  change ev (∑ b, sign (rect R (C b)) • atom d (C b)) = _
  rw [map_sum,Fintype.sum_eq_single (block f p)]
  · rfl
  · intro b hb
    have hn : ¬inside (C b) p := fun h => hb (hc b p h).symm
    simp [ev,atom,hn]

theorem direction_norm {f : V → L} {C : L × L → Cut V}
    (hc : Within f C) {d : V → ℝ} (hd : ∀ v, 0 < d v) (R : Mat V) :
    ‖direction d R C‖ ≤ mass d := by
  apply le_of_sq_le_sq _ (mass_nn hd)
  rw [EuclideanSpace.real_norm_sq_eq,← root_sum hd]
  apply sum_le_sum
  intro p _
  rw [direction_entry hc]
  by_cases h : inside (C (block f p)) p
  · unfold sign
    split <;> simp [atom,h]
  · simp [atom,h,sq_nonneg]

theorem discrepancy (A : Mat V) {d : V → ℝ}
    (Y z : Vec (V × V)) (C : L × L → Cut V) :
    |tests (A - raw d z) C - ⟪Y-z,direction d (A - raw d z) C⟫| ≤
      tests (A - raw d Y) C := by
  rw [direction,inner_sum,tests,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro b _
  rw [inner_smul_right,inner_sub_left,← dual,← dual,rect_sub,rect_sub]
  unfold sign
  split
  next h =>
    rw [abs_of_nonneg h,one_mul,sub_sub_sub_cancel_right]
  next h =>
    rw [abs_of_neg (lt_of_not_ge h),neg_one_mul,← neg_sub',abs_neg,sub_sub_sub_cancel_right]

end GraphRegularity.Oracle
