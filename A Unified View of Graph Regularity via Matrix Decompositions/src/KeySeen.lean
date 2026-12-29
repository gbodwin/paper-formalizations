import KeySearch
namespace GraphRegularity.Gate.Key
open Machine TableRun
variable {n r b D : ℕ} {w : DistQ n}
def files (C : Fin r → Cut (Fin n)) (b : ℕ) (w : DistQ n) (D : ℕ) (U : Finset (Fin n))
    (L : List (Finset (Fin n))) := L.flatMap fun X => Gate.row (code C b w D U X)
def checks (k l m : ℕ) := l*(k+1+(k+1)+1)+1+(l*(k+1)+m+1)
variable (C : Fin r → Cut (Fin n)) (U : Finset (Fin n))
theorem fileSize (L : List (Finset (Fin n))) :
    (files C b w D U L).length = L.length*(size n r b+1) := by
  induction L with
  | nil => simp [files]
  | cons X L ih =>
    rw [files,List.flatMap_cons,← files,List.length_append,ih,List.length_cons,Nat.succ_mul]
    simp [Gate.row,add_comm]
theorem search (h : Input b D w) (X : Finset (Fin n)) (hx : X ⊆ U)
    (L : List (Finset (Fin n))) (hl : ∀ Y ∈ L, Y ⊆ U) (t : Rows) :
    let x := code C b w D U X
    let u := files C b w D U L
    Within Search.step (checks (size n r b) L.length t.length)
      (.next x u t) (.done x (t.reverse ++ u) (seen (compareKeys w C D U) X L).1) := by
  induction L generalizing t with
  | nil =>
    intro x u
    have a := Search.flushT x [] t false
    rw [checks,List.length_nil,zero_mul,zero_mul,zero_add,zero_add,add_comm 1]
    exact .exactT (.cons rfl a)
  | cons Y L ih =>
    intro x u
    let y := code C b w D U Y
    let g := files C b w D U L
    let k := size n r b
    have lx : x.length = k := sizeEq _ _ _ _ _ _
    have ly : y.length = k := sizeEq _ _ _ _ _ _
    have lr : (Gate.row y).length = k+1 := by simp [Gate.row,ly]
    have a := Search.one x y g t (lx.trans ly.symm)
    rw [lx] at a
    have e : x = y ↔ (compareKeys w C D U X Y).1 = true := exactKey C h hx (hl Y (by simp))
    have eq : u = Gate.row y ++ g := rfl
    rw [eq,seen,List.length_cons]
    by_cases q : (compareKeys w C D U X Y).1 = true
    · rw [ite_eq_left (e.mpr q)] at a
      simp only [q,↓reduceIte]
      have p := Search.flushT x g ((Gate.row y).reverse ++ t) true
      rw [List.reverse_append,List.reverse_reverse,List.append_assoc,List.length_append,
        List.length_reverse,lr] at p
      exact (Within.exactT (a.trans p)).mono (by unfold checks k; rw [Nat.succ_mul,Nat.succ_mul]; omega)
    · rw [ite_eq_right (mt e.mp q)] at a
      simp only [ite_eq_right q]
      have p := ih (fun Z z => hl Z (List.mem_cons_of_mem _ z)) ((Gate.row y).reverse ++ t)
      dsimp only at p
      rw [List.reverse_append,List.reverse_reverse,List.append_assoc,List.length_append,
        List.length_reverse,lr] at p
      exact ((Within.exactT a).trans p).mono (by unfold checks k; rw [Nat.succ_mul,Nat.succ_mul]; omega)
end GraphRegularity.Gate.Key
