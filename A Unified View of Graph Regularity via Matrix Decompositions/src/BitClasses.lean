import BitRow
namespace GraphRegularity.Occ.Stack
variable {n : ℕ} {I : Type}

def bits (xs : List I) (D : I × I → Bool) (i : I) := xs.map fun j => D (i,j)
def mask (xs : List I) (x : I → ℕ) (a : ℕ) := xs.map fun j => decide (x j = a)

theorem kept (xs y : List I) (i : I) (D : I × I → Bool) (x : I → ℕ)
    (eq : ∀ i j, D (i,j) = true ↔ x i = x j) :
    keep (xs.length+1) (bits (xs ++ i::y) D i) = true ↔ x i ∉ y.map x := by
  have t : (bits (xs ++ i::y) D i).drop (xs.length+1) = y.map (fun j => D (i,j)) := by
    unfold bits
    rw [List.map_append,List.map_cons,← List.drop_drop, List.drop_append_of_le_length (by simp)]
    have e : (xs.map (fun j => D (i,j))).drop xs.length = [] := List.drop_eq_nil_of_le (by simp)
    rw [e]
    rfl
  unfold keep
  rw [t]
  simp [List.mem_map,eq]
  grind

theorem gather_eq (D : I × I → Bool) (x : I → ℕ)
    (eq : ∀ i j, D (i,j) = true ↔ x i = x j) (xs y : List I) :
    gather (xs.length+1) (y.map (bits (xs ++ y) D)) =
      (y.map x).dedup.map (mask (xs ++ y) x) := by
  induction y generalizing xs with
  | nil => simp [gather]
  | cons i y ih =>
    have g := ih (xs ++ [i])
    simp only [List.append_assoc,List.singleton_append,List.length_append,List.length_singleton] at g
    have r : bits (xs ++ i::y) D i = mask (xs ++ i::y) x (x i) := by
      apply List.map_congr_left
      intro j _
      exact Bool.eq_iff_iff.mpr (by simp [eq,eq_comm])
    rw [List.map_cons,gather,g,List.map_cons,List.dedup_cons]
    simp only [kept xs y i D x eq]
    by_cases p : x i ∈ y.map x <;> simp [p,r]

def inputRows (D : Fin n × Fin n → Bool) := (List.finRange n).map (bits (List.finRange n) D)
def classes (x : Fin n → ℕ) :=
  ((List.finRange n).map x).dedup.map (mask (List.finRange n) x)

theorem classesRun (D : Fin n × Fin n → Bool) (x : Fin n → ℕ)
    (eq : ∀ i j, D (i,j) = true ↔ x i = x j) :
    step^[ticks n 1 n] (start (tape (inputRows D))) =
    ⟨.stop,[],[],1+n,0,tape (classes x).reverse⟩ := by
  have g := gather_eq D x eq [] (List.finRange n)
  have w : ∀ v ∈ inputRows D, v.length = n := by
    simp [inputRows,bits]
  have h : (inputRows D).length = n := by simp [inputRows]
  have t := allRows n 1 (inputRows D) [] w (by omega)
  simp only [h,List.append_nil] at t
  change gather 1 (inputRows D) = classes x at g
  rw [g] at t
  exact t

end GraphRegularity.Occ.Stack
