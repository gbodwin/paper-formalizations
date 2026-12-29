import PublicGoods.TaggedBound
set_option autoImplicit false
namespace PublicGoods.Exact
open Economy
variable {n k : ℕ}

def lane (i : Fin n) (r : Row n) : Row (n*n) :=
  ⟨r.bias,fun t =>
    let p := finProdFinEquiv.symm t
    if p.1 = i then r.coeff p.2 else 0⟩

def slice (t : RV (n*n)) (i : Fin n) : RV n := fun j => t (finProdFinEquiv (i,j))

theorem lane_eval (i : Fin n) (r : Row n) (t : RV (n*n)) :
    (lane i r).eval t = r.eval (slice t i) := by
  simp only [Row.eval,lane]
  rw [← (finProdFinEquiv (m := n) (n := n)).sum_comp, Fintype.sum_prod_type]
  simp [apply_ite,ite_mul,slice]

def diagTag (D : Data n k) (x : QV n) (i : Fin n) (l : Fin (k+1)) : Tagged (n*n) n :=
  ⟨lane i (scaled x ((D i l).shift (payQ D x i))),atom i i⟩

def crossTag (x : QV n) (i j : Fin n) : Tagged (n*n) n :=
  ⟨⟨0,fun t => (if t = finProdFinEquiv (j,j) then x j else 0) -
    (if t = finProdFinEquiv (i,j) then x j else 0)⟩,atom i j⟩

theorem cross_eval (x : QV n) (t : RV (n*n)) (i j : Fin n) :
    (crossTag x i j).row.eval t =
      liftQ x j * slice t j j - liftQ x j * slice t i j := by
  simp only [crossTag,Row.eval,Rat.cast_zero,zero_add,Rat.cast_sub,sub_mul,
    Finset.sum_sub_distrib,apply_ite (fun q : ℚ => (q:ℝ)),ite_mul,zero_mul,
    Fintype.sum_ite_eq',liftQ,slice]

def grid (D : Data n k) (ids : List (Fin n)) (x : QV n) :=
  (ids ×ˢ List.finRange (k+1)).map (fun il => diagTag D x il.1 il.2) ++
    ((ids ×ˢ ids).filter (fun ij => decide (ij.1 ≠ ij.2))).map (fun ij => crossTag x ij.1 ij.2)

theorem grid_size (D : Data n k) (ids : List (Fin n)) (x : QV n) :
    (grid D ids x).length ≤ ids.length*(k+1) + ids.length*ids.length := by
  simp only [grid,List.length_append,List.length_map,List.length_product,List.length_finRange]
  apply Nat.add_le_add_left
  exact (List.length_filter_le _ _).trans_eq (List.length_product _ _)

def fromGrid (S : Finset (Fin n)) (x : QV n) (t : RV (n*n)) : Rows S :=
  fun i => restrict S (liftQ x * slice t i)

theorem fromGrid_box (S : Finset (Fin n)) (x : QV n) (hx : feasibleQ x)
    (t : RV (n*n)) (ht : t ∈ Box) (i : S) :
    fromGrid S x t i ∈ Set.Icc 0 (restrict S (liftQ x)) := by
  have h0 := ((feasible_iff _).mp hx).1
  refine ⟨fun j => mul_nonneg (h0 j) (ht.1 (finProdFinEquiv (i.val,j.val))),fun j => ?_⟩
  simpa [fromGrid,restrict,slice] using mul_le_mul_of_nonneg_left (ht.2 (finProdFinEquiv (i.val,j.val)))
    (h0 j.val)

theorem grid_surj (S : Finset (Fin n)) (x : QV n) (hx : feasibleQ x)
    (Y : Rows S) (hy : ∀ i, Y i ∈ Set.Icc 0 (restrict S (liftQ x))) :
    ∃ t ∈ Box, fromGrid S x t = Y := by
  have h0 := ((feasible_iff _).mp hx).1
  have h (i : S) := scale_surj (ids := List.finRange n) h0 (pad_le S h0 (hy i))
    (fun j hj => False.elim (hj (List.mem_finRange j)))
  choose b hb _ he using h
  let f : Fin n → RV n := fun i => if hi : i ∈ S then b ⟨i,hi⟩ else 0
  have hf (i : Fin n) : f i ∈ Box := by
    unfold f
    split
    · exact hb _
    exact zero_box
  let t : RV (n*n) := fun j => f (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  refine ⟨t,⟨fun j => (hf _).1 _,fun j => (hf _).2 _⟩,?_⟩
  ext i j
  have eq : slice t i.val = b i := by
    ext u
    simp only [slice,t,Equiv.symm_apply_apply]
    simp [f,i.prop]
  change (liftQ x * slice t i.val) j.val = _
  rw [eq,he,pad_val]

end PublicGoods.Exact
