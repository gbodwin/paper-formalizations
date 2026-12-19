import OnlineReachabilityPreservers.RoutePackingCleaning

/-! The first q paths leave 0, the next q leave 1 and the last is
[0,1]. Each leaf is the target of one path from each start. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Shore.Fan
open Finset HalfCrossing Comparison
local notation "Before" => SourceAudit.BeforeIn
variable {q : ℕ}
local notation "V" => Fin (q+2)
local notation "I" => Fin (2*q+1)

def edge (q : ℕ) (i : Fin (2*q+1)) : Fin (q+2) × Fin (q+2) :=
  if h : i.val < q then (0,⟨i.val+2,by omega⟩)
  else if h' : i.val < 2*q then (1,⟨i.val-q+2,by omega⟩)
  else (0,1)

def rows (q : ℕ) : Family (q+2) (2*q+1) := fun i => [(edge q i).1,(edge q i).2]

theorem edge_spec (i : I) :
    (i.val < q ∧ (edge q i).1.val = 0 ∧ (edge q i).2.val = i.val+2) ∨
    (q ≤ i.val ∧ i.val < 2*q ∧ (edge q i).1.val = 1 ∧ (edge q i).2.val = i.val-q+2) ∨
    (i.val = 2*q ∧ (edge q i).1.val = 0 ∧ (edge q i).2.val = 1) := by
  have one : (1 : V).val = 1 := by simp
  unfold edge
  split_ifs with h k
  · exact .inl ⟨h,rfl,rfl⟩
  · exact .inr (.inl ⟨le_of_not_gt h,k,one,rfl⟩)
  · exact .inr (.inr ⟨by omega,rfl,one⟩)

theorem increasing (i : I) : (edge q i).1 < (edge q i).2 := by
  have := edge_spec i
  omega

theorem distinct : Function.Injective (edge q) := by
  intro i j eq
  have a := edge_spec i
  rw [eq] at a
  have b := edge_spec j
  omega

theorem linear : Unique (rows q) := by
  intro i j x y ne xi xj yi yj
  have diff : edge q i ≠ edge q j := fun eq => ne (distinct eq)
  have up := increasing i
  have other := increasing j
  have bad : (edge q i).1 ≠ (edge q j).1 ∨ (edge q i).2 ≠ (edge q j).2 := by
    by_contra! eq
    exact diff (Prod.ext eq.1 eq.2)
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at xi xj yi yj
  omega

theorem step {i : I} {x y : V} (s : Before (rows q) i x y) :
    x = (edge q i).1 ∧ y = (edge q i).2 := by
  have ne := listBefore_ne s
  have h := increasing i
  have a := s.1
  have b := s.2.1
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at a b
  rcases a with rfl|rfl <;> rcases b with rfl|rfl
  · contradiction
  · exact ⟨rfl,rfl⟩
  · have bad := s.2.2
    simp [rows] at bad
  · contradiction

theorem valid (q : ℕ) : LiteralHalf 6 (rows q) := by
  refine ⟨?_,?_,?_⟩
  · intro i j eq
    simp only [rows,List.cons.injEq] at eq
    exact distinct (Prod.ext eq.1 eq.2.1)
  · intro i
    simp [rows,(increasing i).ne]
  intro k _ b early
  have up : ∀ i x y, Before (rows q) i x y → x < y := by
    intro i x y e
    obtain ⟨rfl,rfl⟩ := step e
    exact increasing i
  have inc : StrictMono b.vertex :=
    Fin.strictMono_iff_lt_succ.mpr fun i => up _ _ _ (b.arcStep i)
  have last := b.arcStep (Fin.last k)
  rw [Fin.succ_last] at last
  have start := inc.monotone (Fin.zero_le (Fin.last k).castSucc)
  obtain ⟨x,z⟩ := step b.riverStep
  obtain ⟨y,z'⟩ := step last
  rw [x,y] at start
  have same := z.symm.trans z'
  have f := edge_spec b.river
  have g := edge_spec (b.arc (Fin.last k))
  omega

theorem total (q : ℕ) : mass (rows q) = 4*q+2 := by
  simp [mass,rows]
  omega

theorem width (q : ℕ) : mass (rows q)/(2*q+1) = 2 := by
  rw [total, show 4*q+2 = 2*(2*q+1) by omega]
  exact Nat.mul_div_cancel _ (by omega)

end OnlineReachabilityPreservers.Shore.Fan
