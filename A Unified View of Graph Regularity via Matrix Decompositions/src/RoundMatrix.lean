import RoundEdges
namespace GraphRegularity.Gate.Edges
variable {V : Type} (f : V → Bool) (A : V → V → Bool)
@[simp] theorem matrixLength (u l : List V) : (matrix A u l).length = u.length*l.length := by
  induction u with
  | nil => simp [matrix]
  | cons i u ih =>
    rw [matrix,List.flatMap_cons,List.length_append,← matrix,ih]
    simp [cells,Nat.succ_mul,add_comm]

theorem tallyBound (v : V) (l : List V) : tally f A v l ≤ l.length := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih =>
    have h : (hit (f v) (f i) (A v i)).toNat ≤ 1 := by
      cases hit (f v) (f i) (A v i) <;> decide
    rw [tally,List.map_cons,List.sum_cons,← tally,List.length_cons,add_comm l.length]
    exact Nat.add_le_add h ih

theorem totalBound (u l : List V) : total f A u l ≤ u.length*l.length := by
  induction u with
  | nil => simp [total]
  | cons i u ih =>
    rw [total,List.map_cons,List.sum_cons,← total,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add ih (tallyBound _ _ _ _)

theorem outerT (u l : List V) (r : Tape) (s : ℕ) :
    Trace step (u.length*(2*l.length+3)+1)
      (.outer (u.map f) (l.map f) (matrix A u l) r s)
      (.clean (l.map f) ((matrix A u l).reverse ++ r) (s + total f A u l)) := by
  induction u generalizing r s with
  | nil =>
    rw [List.length_nil,zero_mul]
    exact .cons rfl (.refl _)
  | cons v u ih =>
    have a := innerT f A v l (u.map f) [] (matrix A u l) r s
    rw [List.append_nil] at a
    have b := backT (u.map f) [] (l.map f).reverse (matrix A u l)
      ((cells A v l).reverse ++ r) (s+tally f A v l)
    rw [List.reverse_reverse,List.append_nil,List.length_reverse,List.length_map] at b
    rw [List.length_cons,show (u.length+1)*(2*l.length+3) =
       l.length+1+(l.length+1)+(u.length*(2*l.length+3)+1) by ring]
    rw [matrix,List.flatMap_cons,← matrix,List.reverse_append,List.append_assoc,
      total,List.map_cons,List.map_cons,List.sum_cons,← total,← add_assoc s]
    exact .cons rfl ((a.trans b).trans (ih _ _))

def time (n : ℕ) := 3*n*n+4*n+3
theorem evaluate (l : List V) :
    Trace step (time l.length)
      (.outer (l.map f) (l.map f) (matrix A l l) [] 0)
      (.done (matrix A l l) (total f A l l) (l.length*l.length+1)) := by
  have a := outerT f A l l [] 0
  rw [List.append_nil,zero_add] at a
  have b := cleanT (l.map f) (matrix A l l).reverse (total f A l l)
  rw [List.length_map] at b
  have c := restoreT (matrix A l l).reverse [] (total f A l l) 1
  rw [List.length_reverse,List.reverse_reverse,List.append_nil,matrixLength,add_comm 1] at c
  convert (a.trans b).trans c using 1
  unfold time; ring
end GraphRegularity.Gate.Edges
