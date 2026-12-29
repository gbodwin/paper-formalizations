import Variational
import FiniteMax
noncomputable section
namespace Sharp
open Notes Spectral Finset Module
open scoped Classical
variable {V W : Type*} [Fintype V] [Fintype W]

theorem top_sq (k : ℕ) (A : Mat V W) : (topRank k A)^2 = ∑ i ∈ range k, energy A i := by
  rw [identity,top,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  rfl

theorem top_le (k : ℕ) (A : Mat V W) : topRank k A ≤ F A := by
  obtain ⟨Q,_,h,hq⟩ := (FiniteMax.rank_max k A).1
  rw [← hq]
  exact Real.sqrt_le_sqrt (by linarith [(frob V W).pyth h,(frob V W).nn (A-Q)])

theorem full (A : Mat V W) : F A = top (Fintype.card W) A := by
  rw [← identity]
  exact le_antisymm ((FiniteMax.rank_max _ A).2
    ⟨A,Matrix.rank_le_card_width A,rfl,rfl⟩) (top_le _ _)

theorem spectral_one (A : Mat V W) : topRank 1 A = A.toEuclideanLin.singularValues 0 := by
  rw [identity]
  simp [top,Real.sqrt_sq (LinearMap.singularValues_nonneg _ _)]

theorem one_to_k (k : ℕ) (A : Mat V W) :
    (topRank k A)^2 ≤ k * (topRank 1 A)^2 := by
  rw [top_sq,spectral_one]
  convert sum_le_card_nsmul (range k) (energy A) (energy A 0) (fun i _ => decreasing A (Nat.zero_le i)) using 1
  simp [energy]

theorem captured (k : ℕ) (A B : Mat V W) (hb : B.rank ≤ k) :
    (F A)^2 - (F (A-B))^2 ≤ (topRank k A)^2 := by
  let g := frob V W
  have ht : g.dot B A ≤ topRank k A * F B :=
    (le_abs_self _).trans (g.test (linear V W) (k := k) hb A)
  have hd : g.dot (A-B) (A-B) = g.dot A A - 2 * g.dot B A + g.dot B B := by
    rw [g.sub,g.comm A (A-B),g.comm B (A-B),g.sub,g.sub,g.comm A B]; ring
  have hu : (F B)^2 = g.dot B B := g.size_sq _
  change g.size A ^ 2 - g.size (A-B) ^ 2 ≤ _
  rw [g.size_sq, g.size_sq, hd,← hu]
  nlinarith [sq_nonneg (topRank k A - F B)]

theorem reduction {A B : Mat V W} (h : (frob V W).dot A B = (frob V W).dot B B) :
    (F (A-B))^2 + (F B)^2 = (F A)^2 := by
  unfold F
  rw [Geometry.size_sq,Geometry.size_sq,Geometry.size_sq]
  exact (frob V W).pyth h

theorem truncate (r k : ℕ) (A : Mat V W) :
    ∃ B : Mat V W, B.rank ≤ r ∧ (topRank k (A-B))^2 ≤ ∑ i ∈ range k, energy A (r+i) := by
  obtain ⟨B,hb,hp,he⟩ := (FiniteMax.rank_max r A).1
  obtain ⟨Q,hq,hc,hd⟩ := (FiniteMax.rank_max k (A-B)).1
  refine ⟨B,hb,?_⟩
  have h := captured (r+k) A (B+Q) ((linear V W).add hb hq)
  rw [← sub_sub,top_sq,sum_range_add,← top_sq, ← he] at h
  rw [← hd]
  linarith [reduction hp,reduction hc]

theorem average (r k : ℕ) (A : Mat V W) :
    ((r:ℝ) + k) * (∑ i ∈ range k, energy A (r+i)) ≤ (k:ℝ) * (F A)^2 := by
  have h := pow_le_pow_left₀ ((frob V W).restricted_nn (linear V W) (r+k) A) (top_le (r+k) A) 2
  rw [top_sq,sum_range_add] at h
  apply le_trans _ (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  have ht (i : ℕ) (_hi : i ∈ range k) :
      (r:ℝ) * energy A (r+i) ≤ ∑ j ∈ range r, energy A j := by
    simpa only [sum_const,card_range,nsmul_eq_mul] using
      (sum_le_sum (s := range r) (fun j hj => decreasing A
        (le_trans (mem_range.mp hj).le (Nat.le_add_right r i))))
  have hu := sum_le_sum ht
  rw [sum_const,card_range,nsmul_eq_mul,← mul_sum] at hu
  linarith

def budget (e : ℝ) (k : ℕ) : ℕ := ⌈(k:ℝ)/e^2⌉₊ - k

theorem upper (A : Mat V W) {e : ℝ} (he : 0 < e) {k : ℕ} (hk : 0 < k) :
    ∃ B : Mat V W, B.rank ≤ budget e k ∧ topRank k (A-B) ≤ e * F A := by
  let r := budget e k
  obtain ⟨B,hb,hu⟩ := truncate r k A
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hrs : (k:ℝ)/e^2 ≤ r+k := by
    rw [← Nat.cast_add, ← Nat.ceil_le]
    unfold r budget
    omega
  have hl := (div_le_iff₀ (sq_pos_of_pos he)).mp hrs
  refine ⟨B,hb,le_of_sq_le_sq ?_ (mul_nonneg he.le ((frob V W).size_nn _))⟩
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < r+k by positivity)
  rw [mul_pow,← mul_assoc]
  exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans ((average r k A).trans
    (mul_le_mul_of_nonneg_right hl (sq_nonneg _)))
end Sharp
