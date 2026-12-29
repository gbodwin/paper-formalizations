import TrialRuntime
import TreeSixteen
namespace GraphRegularity.Gate.Trial.Handoff
open Machine Addr Cost
variable {n r w j k κ U : ℕ} {τ ε : ℚ} {A : MatrixQ n} {g : Fin n → Fin n → Bool}
namespace Pad
open Compact
variable {x : ℚ} {W : ℕ}
theorem field (l : w ≤ W) (h : Fits w (rep x)) (s t : Store) :
    Within Compact.step (Compact.per W) (.next W (record w x ++ s) t)
      (.next W s ((record W x).reverse ++ t)) := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le l
  let z := decide (x.num<0)
  let a := digits w x.num.natAbs x.den
  have g := takeT u 0 s t z w x.num.natAbs x.den
  rw [add_comm u w,zero_add] at g
  have c := padT u w s (a.reverse ++ t) z
  have r := restoreT (w+u) 0 s (.inl z::((blanks u).reverse ++ (a.reverse ++ t)))
  rw [zero_add] at r
  rw [record,record,extend w x.num.natAbs x.den u h.1 h.2,List.reverse_append,List.reverse_append,
    List.append_assoc,List.append_assoc,List.append_assoc]
  rw [show per (w+u)=w+1+(u+1)+(w+u+1)+1 by unfold Compact.per;omega]
  refine .cons ?_ ((g.trans c).trans r)
  rw [List.singleton_append]
  cases digits w x.num.natAbs x.den <;> rfl
theorem fields (l : w ≤ W) (xs : List ℚ) (h : ∀ x ∈ xs, Fits w (rep x)) (t : Store) :
    Within Compact.step (xs.length*Compact.per W) (.next W (table w xs) t) (.next W [] ((table W xs).reverse ++ t)) := by
  induction xs generalizing t with
  | nil => rw [List.length_nil,zero_mul];exact .exactT (.refl _)
  | cons x xs ih =>
    rw [List.length_cons,Nat.succ_mul,add_comm,table_cons,table_cons,List.reverse_append,List.append_assoc]
    exact (field l (h x (by simp)) _ _).trans (ih (fun y hy => h y (by simp [hy])) _)
theorem fixed (x : ℚ) (h : Fits 1 (rep x)) (l : 1 ≤ W) (s t : Store) :
    Within Compact.step (Compact.per W) (.next W (record 1 x++s) t)
      (.next W s ((record W x).reverse++t)) := field l h s t
end Pad
end GraphRegularity.Gate.Trial.Handoff
