import Directed.MakeFinal
namespace Directed.Maker
open Finset Fair
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [LinearOrder J]

def width (s : ℕ) := (s+2)*(s+1)

theorem grid_bound (s : ℕ) : (Rational.grid s).card ≤ width s := by
  unfold Rational.grid
  apply card_biUnion_le.trans
  refine (sum_le_sum (g:=fun _ => s+1) (fun i _ => card_image_le.trans_eq (card_range _))).trans_eq ?_
  simp [width]

theorem vector_bound (I : Type) [Fintype I] [DecidableEq I] {s H : ℕ} (h : s ≤ H) :
    (Rational.vectors I s).card ≤ (width H)^Fintype.card I := by
  rw [Rational.vectors,Fintype.card_piFinset,prod_const,card_univ]
  apply Nat.pow_le_pow_left
  exact (grid_bound _).trans (by unfold width; gcongr)

theorem search_height {A : I → J → ℚ} {b : I → ℚ} {d u : J → ℚ} {v : I → ℚ}
    (hu : LP.Primal A b u) (hv : LP.Dual A d v)
    {x : J → ℚ} {y : I → ℚ} (hx : LP.Primal A b x) (hy : LP.Dual A d y)
    (eq : ∑ j, d j*x j = ∑ i, b i*y i) :
    Nat.find (terminates hu hv) ≤ max (Rational.height x) (Rational.height y) := by
  apply Nat.find_min'
  exact ⟨x,mem_filter.mpr ⟨Rational.mem_vectors hx.1 (le_max_left ..),hx,mem_image.mpr
    ⟨y,mem_filter.mpr ⟨Rational.mem_vectors hy.1 (le_max_right ..),hy⟩,eq.symm⟩⟩⟩

def volume (I J : Type) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (s : ℕ) :=
  ∑ i ∈ range (s+1), ((Rational.vectors I i).card + (Rational.vectors J i).card)

theorem volume_bound (I J : Type) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {s H : ℕ} (h : s ≤ H) :
    volume I J s ≤ (H+1)*(width H ^ Fintype.card I + width H ^ Fintype.card J) := by
  unfold volume
  refine (sum_le_sum (g:=fun _ => width H ^ Fintype.card I + width H ^ Fintype.card J)
    (fun i hi => Nat.add_le_add (vector_bound _ ((Nat.le_of_lt_succ (mem_range.mp hi)).trans h))
      (vector_bound _ ((Nat.le_of_lt_succ (mem_range.mp hi)).trans h)))).trans ?_
  rw [sum_const,card_range,smul_eq_mul]
  gcongr; omega

omit [LinearOrder J] in
theorem row_count (R : Finset (Finset J)) :
    Fintype.card (J ⊕ ↥R) ≤ Fintype.card J + 2^Fintype.card J := by
  rw [Fintype.card_sum,Fintype.card_coe,← Fintype.card_finset]
  exact Nat.add_le_add_left (card_le_univ _) _

def nodes {X : Type} : Code X → ℕ
  | .emit _ => 1
  | .fork _ l r => nodes l + nodes r + 1
theorem binary {X : Type} (c : Code X) : nodes c + 1 = 2*leaves c := by
  induction c with
  | emit => rfl
  | fork q l r il ir => rw [nodes,leaves]; omega

theorem representation {X : Type} (c : Code X) {d : ℕ} (h : c.depth ≤ d) :
    nodes c + 1 ≤ 2^(d+1) := by
  rw [binary,pow_succ']
  exact Nat.mul_le_mul_left _ ((size c).trans (Nat.pow_le_pow_right (by decide) h))
end Directed.Maker
