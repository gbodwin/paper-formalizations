import Spanning.LevelPlan

namespace Spanning.Levels
open Finset
variable {n k : ℕ} {I : Input n} {p q : Schedule I}

theorem before {t : ℕ} (ch : ∀ i < t, chosen p i = chosen q i)
    (rows : ∀ i < t, p.sample i = q.sample i) : start p t = start q t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have e := ih (fun i l => ch i (by omega)) (fun i l => rows i (by omega))
    rw [start,start,e]
    funext v
    have a : live p t (start q t) = live q t (start q t) := by
      funext w
      simp only [live,ch t (by omega)]
    simp only [advance,pick,a,rows t (by omega)]

variable (I : Input n) (x : Marks n k) (y : Rows n k)

theorem change_marks (t : Fin k) (z : Vertex n → Bool) :
    start (plan I (Function.update x t z,y)) t.val = start (plan I (x,y)) t.val := by
  refine before ?_ (fun _ _ => rfl)
  intro i lt
  funext c
  have le := lt.trans t.isLt
  have ne : (⟨i,le⟩ : Fin k) ≠ t := fun e => lt.ne (congrArg Fin.val e)
  simp [chosen,plan,readMarks,le,Function.update_of_ne ne]

theorem change_rows (t : Fin (k+1)) (z : Vertex n → Finset (Vertex n)) :
    start (plan I (x,Function.update y t z)) t.val = start (plan I (x,y)) t.val := by
  refine before (fun _ _ => rfl) ?_
  intro i lt
  funext c
  have le := lt.trans t.isLt
  have ne : (⟨i,le⟩ : Fin (k+1)) ≠ t := fun e => lt.ne (congrArg Fin.val e)
  simp [plan,readRows,le,Function.update_of_ne ne]

theorem new_chosen (t : Fin k) (z : Vertex n → Bool) :
    chosen (plan I (Function.update x t z,y)) t.val = z := by
  funext c
  simp [chosen,plan,readMarks,t.isLt]

theorem new_near (t : Fin k) (z : Vertex n → Bool) (v : Vertex n) :
    near (plan I (Function.update x t z,y)) t.val v = near (plan I (x,y)) t.val v := by
  ext c
  rw [near,near,mem_filter,mem_filter]
  simp only [adjacent,change_marks I x y t z]

theorem new_pool (t : Fin (k+1)) (z : Vertex n → Finset (Vertex n)) (v : Vertex n) :
    pool (plan I (x,Function.update y t z)) t.val v = pool (plan I (x,y)) t.val v := by
  simp only [pool,live,change_rows I x y t z]
  rfl

theorem new_adjacent (t : Fin (k+1)) (z : Vertex n → Finset (Vertex n)) (v c : Vertex n) :
    adjacent (plan I (x,Function.update y t z)) t.val v c =
      adjacent (plan I (x,y)) t.val v c := by
  simp only [adjacent,change_rows I x y t z]

end Spanning.Levels
