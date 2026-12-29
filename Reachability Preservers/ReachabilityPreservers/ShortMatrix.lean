import ReachabilityPreservers.ShortTerms

namespace ReachabilityPreservers.MDGC.Sparse
open ReachabilityPreservers.Short
variable {V : Type*} [LinearOrder V] [Fintype V]

def terms (r : Row V) := r.lhs :: r.rhs
def supportSet (T : Tree V) (Q : Graph V) :=
  (fees [] T ++ (rows T Q).flatMap terms).toFinset

abbrev Column (T : Tree V) (Q : Graph V) := ↥(supportSet T Q)
abbrev Index (T : Tree V) (Q : Graph V) := Fin (rows T Q).length

def coeff (r : Row V) (f : Term V → ℤ) := tally r.rhs f - f r.lhs

def matrix (T : Tree V) (Q : Graph V) : LP (Column T Q) (Index T Q) where
  a j i := coeff ((rows T Q).get j) (fun t => entry t i.val)
  b j := coeff ((rows T Q).get j) constant
  c i := tally (fees [] T) (fun t => entry t i.val)

omit [LinearOrder V] [Fintype V] in
theorem zero_fees (T : Tree V) (a : Addr) : tally (fees a T) constant = 0 := by
  induction T generalizing a with
  | leaf | nil => simp [tally,fees]
  | gate E q t h => simp [tally] at h; simp [tally,fees,constant,List.sum_replicate,h]
  | fork l r h k => simp [tally] at h k; simp [tally,fees,h,k]

variable {T : Tree V} {Q : Graph V} {x : Column T Q → ℚ} {y : Assignment V}

theorem amount_eq (h : represents x y) : val (matrix T Q).c x = objective T y := by
  have e := total h (fees [] T) (fun t m => by simp [supportSet,m])
  rw [zero_fees,Int.cast_zero,add_zero,price] at e
  exact e

theorem row_eq (h : represents x y) (j : Index T Q) :
    0 ≤ (matrix T Q).slack j x ↔ holds y ((rows T Q).get j) := by
  let r := (rows T Q).get j
  have sub (t) (m : t ∈ terms r) : t ∈ supportSet T Q :=
    List.mem_toFinset.mpr (List.mem_append.mpr (.inr
      (List.mem_flatMap.mpr ⟨r,List.get_mem _ _,m⟩)))
  have a := h r.lhs (sub _ (List.mem_cons_self ..))
  have b := total h r.rhs (fun t m => sub _ (List.mem_cons_of_mem _ m))
  change 0 ≤ val (fun i : Column T Q => coeff r (fun t => entry t i.val)) x +
    coeff r constant ↔ holds y r
  rw [holds,← b,← a]
  simp only [val,coeff,Int.cast_sub,sub_mul,Finset.sum_sub_distrib]
  constructor <;> intro u <;> linarith

theorem equivalence (h : represents x y) :
    (matrix T Q).feasible x ↔ check y (rows T Q) = true := by
  rw [check_iff]
  constructor
  · intro f r m
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp m
    exact (row_eq h j).mp (f j)
  · exact fun f j => (row_eq h j).mpr (f _ (List.get_mem _ j))

theorem nonnegative (x : Column T Q → ℚ) (h : (matrix T Q).feasible x) :
    0 ≤ val (matrix T Q).c x := by
  rw [amount_eq (unpacked x)]
  exact bill_nn (project ((equivalence (unpacked x)).mp h)).1

theorem feasible_iff (T : Tree V) (Q : Graph V) (fixed : shape T = T) :
    (∃ x, (matrix T Q).feasible x) ↔ 1 ≤ funds T Q := by
  rw [← can_tree fixed]
  constructor
  · rintro ⟨x,h⟩
    exact ⟨_,(fill_shape _ _ _).trans fixed,project ((equivalence (unpacked x)).mp h)⟩
  · rintro ⟨u,e,h⟩
    obtain ⟨v,rfl⟩ := realized e
    exact ⟨_,(equivalence (T := T) (Q := Q) (packed (actual T v) _)).mpr ((lift_iff _ _ _).mpr h)⟩
end ReachabilityPreservers.MDGC.Sparse
