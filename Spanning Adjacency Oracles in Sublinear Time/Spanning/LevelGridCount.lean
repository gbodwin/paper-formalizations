import Spanning.LevelBoundary
import Spanning.LevelTransport
import Spanning.LevelJoint

namespace Spanning.Levels
open Finset
variable {n k M j p : ℕ} {K A B : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Fintype B] [DecidableEq B]

theorem grid_defined {n k p : ℕ} {x : Grid n k} (no : ¬boundary p x) :
    ∃ z, gridRead p x = some z := by
  let z := fun i v => decide (x i v < p)
  refine ⟨z,(chooseAll_iff ..).mpr fun i => (chooseAll_iff ..).mpr fun v => ?_⟩
  have ne : x i v ≠ p := fun eq => no ⟨i,v,eq⟩
  rcases lt_or_gt_of_ne ne with lt|gt
  · simp [markBit,z,lt]
  · simp [markBit,z,gt,not_lt.mpr gt.le]

open Classical in
theorem dom_small {μ : Law K B} {f : A → Option B} {E : Finset A} {q : ℕ}
    (h : Dominated E f μ) {P : B → Prop} (tail : μ.prob P ≤ 1/(q:K)) (pos : 0 < q) :
    q*(E.filter fun a => ∃ y, f a = some y ∧ P y).card ≤ E.card := by
  have d := (dom_count h P).trans (mul_le_mul_of_nonneg_left tail (Nat.cast_nonneg _))
  have a : (0:K) < q := by exact_mod_cast pos
  rw [← mul_div_assoc,mul_one,le_div_iff₀ a,mul_comm] at d
  exact_mod_cast d

theorem enough_cells (hn : 2 ≤ n) (le : k+1 ≤ n) :
    n^95*(k*n) ≤ 2^(Nat.clog 2 n*100) := by
  calc
    _ ≤ n^95*n^2 := Nat.mul_le_mul_left _ (by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega))
    _ = n^97 := by rw [← pow_add]
    _ ≤ n^100 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ (2^Nat.clog 2 n)^100 := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) n) _
    _ = _ := by rw [pow_mul]

def Passes (I : Input n) (p : ℕ) (m : Vertex n → ℕ) (P : Tape n k → Prop)
    (x : InputData n k) := ∃ a, unpack I p m x = some a ∧ P a

open Classical in
theorem count_bad (I : Input n) (m : Vertex n → ℕ) (hn : 2 ≤ n)
    (le : k+1 ≤ n) (p : ℕ) (P : Tape n k → Prop) {μ : Law K (Tape n k)}
    (h : Dominated (tickets I k (2^(Nat.clog 2 n*100))) (unpack I p m) μ)
    (tail : μ.prob (fun a => ¬P a) ≤ 1/(n:K)^95) :
    let M := 2^(Nat.clog 2 n*100)
    let E := tickets I k M
    n^94*(E.filter fun x => ¬Passes I p m P x).card ≤ E.card := by
  intro M E
  let B := ((inputGrid n k M).filter fun x => ∃ i v, x i v = p) ×ˢ inputRanks I k
  let C := E.filter fun x => ∃ y, unpack I p m x = some y ∧ ¬P y
  have sub : (E.filter fun x => ¬Passes I p m P x) ⊆ B ∪ C := by
    intro x hx
    obtain ⟨mem,bad⟩ := mem_filter.mp hx
    obtain ⟨g,r⟩ := mem_product.mp mem
    by_cases b : boundary p x.1
    · exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨g,b⟩,r⟩)
    · obtain ⟨z,e⟩ := grid_defined b
      have eq : unpack I p m x = some (z,rankRead I m x.2) := (both_iff).mpr ⟨e,rfl⟩
      exact mem_union_right _ (mem_filter.mpr ⟨mem,_,eq,fun q => bad ⟨_,eq,q⟩⟩)
  have c : n^95*C.card ≤ E.card := by
    have d := dom_small (q := n^95) h
      (P := fun y => ¬P y) (by push_cast; exact tail) (Nat.pow_pos (by omega))
    apply le_trans _ d
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro x hx
    simp only [C,mem_filter] at hx ⊢
    exact hx
  have b : n^95*B.card ≤ E.card := by
    unfold B E tickets
    rw [card_product,card_product,← mul_assoc]
    apply Nat.mul_le_mul_right
    have e := Nat.mul_le_mul_left (n^95) (grid_error p n k M)
    rw [← mul_assoc (n^95) (k*n)] at e
    have e := e.trans (Nat.mul_le_mul_right _ (enough_cells hn le))
    rw [mul_left_comm (n^95)] at e
    exact Nat.le_of_mul_le_mul_left e (show 0 < M from Nat.two_pow_pos _)
  have a := (Nat.mul_le_mul_left (n^95) ((card_le_card sub).trans (card_union_le ..))).trans
    ((Nat.mul_add ..).le.trans (Nat.add_le_add b c))
  rw [pow_succ,mul_comm (n^94),mul_assoc] at a
  exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ hn).trans
    (a.trans_eq (two_mul _).symm)) (by decide : 0 < (2:ℕ))

end Spanning.Levels
