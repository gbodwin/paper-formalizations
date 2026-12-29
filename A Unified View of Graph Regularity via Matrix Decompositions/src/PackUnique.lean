import PackBuffer
namespace GraphRegularity.Gate.Pack
open Addr Machine PositiveSelector NotesBridge SelectorRun Cost
variable {n b w k l : ℕ} {A : QMat n} {d : Fin n → ℕ} {r : Bank} {a c : Cmd}
theorem single_le {x y : ℚ} (hx : Fits w (rep x)) (hy : Fits w (rep y))
    (eq : record w x = record w y) : x ≤ y := by
  have a := runTable w [x,x] 0 1 (by simp) (by simp) hx hx
  have t := runTable w [x,y] 0 1 (by simp) (by simp) hx hy
  simp only [List.length_cons,List.length_nil,table_cons,List.getElem_cons_zero,List.getElem_cons_succ,
    le_refl,decide_true,eq] at a t
  rw [a] at t
  exact of_decide_eq_true (Device.done.inj t).2.symm
theorem tableInj {x y : List ℚ} (hx : Level.Sized w x) (hy : Level.Sized w y)
    (eq : table w x = table w y) : x = y := by
  have len : x.length = y.length := by
    have t := congrArg List.length eq
    rw [table_length,table_length] at t
    exact Nat.eq_of_mul_eq_mul_right (by omega) t
  induction x generalizing y with
  | nil => exact (List.eq_nil_of_length_eq_zero len.symm).symm
  | cons a x ih =>
    cases y with
    | nil => simp at len
    | cons c y =>
      rw [table_cons,table_cons] at eq
      obtain ⟨u,v⟩ := List.append_inj eq (by simp)
      have p := hx a (by simp)
      have q := hy c (by simp)
      rw [le_antisymm (single_le p q u) (single_le q p u.symm)]
      exact congrArg _ (ih (fun z h => hx z (by simp [h])) (fun z h => hy z (by simp [h]))
        v (Nat.succ.inj len))

open LP
def shape (n : ℕ) (B : Dense) :=
  B.1.length = (constraints n).length ∧ ∀ r ∈ B.1, r.1.length = (coordinates n).length
theorem shaped (g : Guess n) : shape n (dense A d g) := by
  simp only [dense,shape,SelectorRun.encode,rows_eq,List.length_map]
  refine ⟨trivial,?_⟩
  intro t h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact List.length_map _
def serial (l : List (List ℚ × ℚ)) (x : List ℚ) := l.flatMap (fun r => r.1 ++ [r.2]) ++ x
theorem unique {x y : List (List ℚ × ℚ)} {u v : List ℚ}
    (hx : shape n (x,u)) (hy : shape n (y,v)) (e : serial x u = serial y v) :
    x = y ∧ u = v := by
  have l := hx.1.trans hy.1.symm
  have a := hx.2
  have c := hy.2
  clear hx hy
  induction x generalizing y with
  | nil =>
    have eq : y = [] := List.eq_nil_of_length_eq_zero l.symm
    subst y;exact ⟨rfl,e⟩
  | cons p x ih =>
    cases y with
    | nil => simp at l
    | cons q y =>
      have t := (a p (by simp)).trans (c q (by simp)).symm
      simp only [serial,List.flatMap_cons,List.append_assoc] at e
      obtain ⟨f,g⟩ := List.append_inj e t
      rw [List.singleton_append,List.singleton_append] at g
      obtain ⟨s,r⟩ := List.cons.inj g
      obtain ⟨i,j⟩ := ih (y:=y) r (Nat.succ.inj l) (fun z h => a z (by simp [h])) (fun z h => c z (by simp [h]))
      exact ⟨congr (congrArg List.cons (Prod.ext f s)) i,j⟩
end GraphRegularity.Gate.Pack
