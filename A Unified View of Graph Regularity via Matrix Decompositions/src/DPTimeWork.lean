import DPTimeBits
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.DPTime
open Algorithmic Algorithmic.Fast GraphRegularity.Dynamic Calibrated

/- Explicit arithmetic and set-operation schedule. A primitive is an indexed
read/write, Boolean, comparison or exact arithmetic operation. The cost to
implement one such operation on an encoding is a separate parameter. -/
variable {V : Type} [Fintype V]

/-- Build subset cardinality. For each coordinate, test and add weights in
both sets, then scale, divide, floor, cap and store the coordinate. -/
def keyWork (D : Output V) (U S : Finset V) :=
  Fintype.card V + ∑ _i : Fin D.len × Bool, (2*U.card + 2*S.card + 5)

/-- Comparing two candidates allows recomputing both keys. -/
def compareWork (D : Output V) (U S T : Finset V) :=
  keyWork D U S + keyWork D U T + 1 + 2*D.len

def slot (n : ℕ) := 2*(n+2*n*(4*n+5)) + 1 + 2*n + (8*n*n + 8*n + 8)

theorem compare_le {D : Output V} (h : D.len ≤ Fintype.card V) (U S T : Finset V) :
    compareWork D U S T ≤ slot (Fintype.card V) := by
  let n := Fintype.card V
  have b (X : Finset V) : keyWork D U X ≤ n + 2*n*(4*n+5) := by
    rw [keyWork,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_bool,smul_eq_mul]
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul
    · unfold n; omega
    · have a := card_le_univ U
      have e := card_le_univ X
      unfold n; omega
  have l := b S
  have r := b T
  unfold n at l r
  unfold compareWork slot
  omega

abbrev Sides (V : Type) := Finset (Finset V)

/-- Precompute a union for each raw pair. Compare keys against the entire
raw batch. This permits duplicate elimination by retaining the first key. -/
def mergeWork (D : Output V) (U : Finset V) (X Y : Sides V) :=
  let F := X ×ˢ Y
  let n := Fintype.card V
  2*n+1 + ∑ p ∈ F, (2*n+1 + ∑ q ∈ F, compareWork D U (p.1 ∪ p.2) (q.1 ∪ q.2))

theorem merge_le {D : Output V} (h : D.len ≤ Fintype.card V)
    (U : Finset V) (X Y : Sides V) :
    mergeWork D U X Y ≤ slot (Fintype.card V)*charge (X.card * Y.card) := by
  let n := Fintype.card V
  let F := X ×ˢ Y
  have u : 2*n+1 ≤ slot n := by unfold slot; omega
  apply le_trans (b := slot n + ∑ _p ∈ F, (slot n + ∑ _q ∈ F, slot n))
  · apply Nat.add_le_add u
    apply sum_le_sum
    intro p _
    apply Nat.add_le_add u
    exact sum_le_sum fun _ _ => compare_le h _ _ _
  rw [sum_const,sum_const,smul_eq_mul,smul_eq_mul,show F.card = _ from card_product X Y]
  change _ ≤ slot n*_
  rw [← scan_room]
  apply le_trans _ (Nat.mul_le_mul_left (slot n) (Nat.le_add_right _ _))
  exact le_of_eq (by ring)

/-- Setup or generation for a vertex subset, plus score scans of the three
objectives. A score reads all ordered pairs and checks feasibility. -/
def finalWork (n k : ℕ) := 4*n+1 + k*(4*n+1) + 3*(k+1)*(8*n*n+8*n+8)

theorem final_le (n k : ℕ) : finalWork n k ≤ slot n*charge k := by
  have x : 4*n+1 ≤ slot n := by unfold slot; omega
  have y : 8*n*n+8*n+8 ≤ slot n := by unfold slot; omega
  unfold finalWork
  apply (Nat.add_le_add (Nat.add_le_add x (Nat.mul_le_mul_left k x))
    (Nat.mul_le_mul_left _ y)).trans
  rw [← scan_room]
  apply le_trans (b := slot n * (1+k+3*(k+1)))
  · exact le_of_eq (by ring)
  · exact Nat.mul_le_mul_left _ (by omega)

variable [Nonempty V]

def treeWork (D : Output V) : Dynamic.Tree V → ℕ
  | .leaf _ => 2*Fintype.card V+1
  | .fork l r => treeWork D l + treeWork D r +
      mergeWork D (nodes l ∪ nodes r) (table D l) (table D r)

theorem tree_le {D : Output V} (h : D.len ≤ Fintype.card V) (t : Dynamic.Tree V) :
    treeWork D t ≤ slot (Fintype.card V) * (build D t).2 := by
  induction t with
  | leaf v =>
    rw [treeWork,build]
    dsimp only
    unfold charge slot
    omega
  | fork l r ih jh =>
    rw [treeWork,build]
    dsimp only
    rw [table_eq,table_eq,mul_add,mul_add]
    exact Nat.add_le_add (Nat.add_le_add ih jh) (merge_le h _ _ _)

def work : Option (Output V) → ℕ
  | some D => treeWork D (tree V) + finalWork (Fintype.card V) (table D (tree V)).card
  | none => finalWork (Fintype.card V) (univ : Sides V).card

variable {A : Mat V} {τ ε C : ℝ} {Q : Mat V → Cut V} {κ a s : ℕ}

theorem work_le (ht : 0 < τ) :
    work (initial A τ Q κ) ≤ slot (Fintype.card V) * (evaluate A (initial A τ Q κ)).2 := by
  have f := fast_record A τ Q κ ht
  cases h : initial A τ Q κ <;> rw [h] at f
  · simp only [work,evaluate,finish,zero_add]
    exact final_le _ _
  · rename_i D
    simp only [work,evaluate,finish,table_eq,mul_add]
    exact Nat.add_le_add (tree_le (D := D) f.2.1 _) (final_le _ _)

def loopWork (A : Mat V) (Q : Mat V → Cut V) (κ : ℕ) (ε : ℝ) :=
  if Loops.useDP A then work (initial A (tol κ (ε/2) (m A)) Q κ)
  else finalWork (Fintype.card V) (generated A)

theorem loopWork_le (he : 0 < ε) :
    loopWork A Q κ ε ≤ slot (Fintype.card V) * (evaluateLoops A Q κ ε).2 := by
  unfold loopWork evaluateLoops
  split
  · rename_i h
    have hm := h.1
    exact work_le (by unfold tol; positivity)
  · exact final_le _ _

end GraphRegularity.DPTime
