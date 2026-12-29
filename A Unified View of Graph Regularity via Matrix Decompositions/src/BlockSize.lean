import DPTimeBits
import CalibrationQueries
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Cost.Block
open GraphRegularity.Uniform DPTime
variable {V : Type} [Fintype V] {G : Graph V} {b c : ℕ} {α : ℝ}

def node (n b c : ℕ) := n*(b+1)+c+1
def matrix (n b c : ℕ) :=
  let d := node n b c
  b + (d+d + (n*n*(b+1)+n*n*(d+d+1))) + 1

theorem readings (ha : ∀ p, Bits b (G.adj p)) (hc : Bits c α) (hp : 0 < α)
    (P : State V) :
    let n := Fintype.card V
    (∀ i, Bits (node n b c) (observed G.adj α i)) ∧
    (∀ p, Bits (matrix n b c) (err G α P p)) ∧
    (∀ k p, Bits (matrix n b c) (localMat (err G α P) P.f k p)) := by
  intro n
  have h (i : V) : Bits (node n b c) (observed G.adj α i) :=
    (Bits.sum fun j => ha (i,j)).add hc
  have hd (i : V) : 0 < observed G.adj α i :=
    add_pos_of_nonneg_of_pos (sum_nonneg fun _ _ => G.adj_nonneg _) hp
  have g (p : V × V) : Bits (matrix n b c) (err G α P p) := by
    unfold err coarse full averaged density weight
    simp only [Pi.sub_apply,root_sq hd]
    have u := subset_sum ha (cell P.f (block P.f p))
    have v := subset_sum (fun q : V × V => (h q.1).mul (h q.2)) (cell P.f (block P.f p))
    rw [Fintype.card_prod] at u v
    exact (ha p).sub (((h p.1).mul (h p.2)).mul (u.div v))
  refine ⟨h,g,fun k p => ?_⟩
  unfold localMat; split
  · exact g p
  · exact Bits.zero

theorem rectangle {A : Mat V} (ha : ∀ p, Bits b (A p)) (C : Cut V) :
    Bits (scoreBits (Fintype.card V) b) |rect A C| := by
  apply Bits.abs
  unfold rect scoreBits
  rw [← Fintype.card_prod]
  apply Bits.sum
  intro p; split
  · exact ha p
  · exact Bits.zero

variable [Nonempty V]
theorem score (ha : ∀ p, Bits b (G.adj p)) (hc : Bits c α) (hp : 0 < α)
    (Q : Mat V → Cut V) (t : ℕ) :
    let n := Fintype.card V
    let d := scoreBits n (matrix n b c)
    Bits (n*n*(d+1)) (amount G α Q (iterate G α Q t)) ∧
    Bits d (singleAmount G α Q (walk G α Q t)) := by
  intro n d
  constructor
  · let P := iterate G α Q t
    have g := (readings ha hc hp P).2.1
    have h := Bits.sum (fun k => rectangle g (cells P.f (ask G α Q P) k))
    rw [Fintype.card_prod] at h
    exact h.mono (Nat.mul_le_mul_right (d+1) (Nat.mul_le_mul (count _ _ _ _) (count _ _ _ _)))
  · exact rectangle (readings ha hc hp _).2.1 _

/-- Direct recomputation schedule. One scan over all pairs per requested entry
for both cell sums. Two tag bits per ordered label pair and an old label
comparison per vertex pair. No ambient tag enumeration. -/
def ops (n l : ℕ) := n*n*(8*n*n+6) + l*l*(6*n*n+2) + n*n*(1+2*(l*l)) + 4*n
def stages (G : Graph V) (Q : Mat V → Cut V) (η : ℝ) (k : ℕ) :=
  if k < Fintype.card V then ∑ i ∈ range k, ops (Fintype.card V)
    (Fintype.card (iterate G (pad V η) Q i).J) else 0

theorem work (G : Graph V) (Q : Mat V → Cut V) (η : ℝ) (k T U : ℕ) :
    let n := Fintype.card V
    T * stages G Q η k + U * requests G Q true η k ≤ T*(n*ops n n) + U*n^3 := by
  intro n
  apply Nat.add_le_add _ (Nat.mul_le_mul_left _ (requests_bound G Q true k η))
  apply Nat.mul_le_mul_left
  unfold stages
  split
  · rename_i hk
    apply le_trans (b := ∑ _ ∈ range k, ops n n)
    · apply sum_le_sum
      intro i _
      have h : Fintype.card (iterate G (pad V η) Q i).J ≤ n := count _ _ _ _
      unfold ops
      gcongr
    · rw [sum_const,card_range,smul_eq_mul]; exact Nat.mul_le_mul_right _ hk.le
  · exact Nat.zero_le _

end GraphRegularity.Cost.Block
