import CompactState
namespace GraphRegularity.Gate.Compact
open Machine
variable {x : ℚ} {w : ℕ}
def per (w : ℕ) := w+1+1+(w+1)+1
theorem field (h : Fits w (rep x)) (s t : Store) :
    Within step (per w) (.next w (encode x ++ s) t)
      (.next w s ((record w x).reverse ++ t)) := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (minimal h)
  let d := span x
  let z := decide (x.num<0)
  let a := digits d x.num.natAbs x.den
  have g := takeT u 0 s t z d x.num.natAbs x.den
  rw [add_comm u d,zero_add] at g
  have c := padT u d s (a.reverse ++ t) z
  have r := restoreT (d+u) 0 s (.inl z::((blanks u).reverse ++ (a.reverse ++ t)))
  rw [zero_add] at r
  rw [record,extend (span x) x.num.natAbs x.den u (fit x).1 (fit x).2,List.reverse_append,List.reverse_append,
    List.append_assoc,List.append_assoc]
  rw [show per (span x+u)=d+1+(u+1)+(d+u+1)+1 by unfold per d;omega]
  refine .cons ?_ ((g.trans c).trans r)
  rw [encode,record,List.append_assoc,List.singleton_append]
  cases digits (span x) x.num.natAbs x.den <;> rfl
theorem fields (l : List ℚ) (h : ∀ x ∈ l, Fits w (rep x)) (t : Store) :
    Within step (l.length*per w) (.next w (pack l) t) (.next w [] ((table w l).reverse ++ t)) := by
  induction l generalizing t with
  | nil => rw [List.length_nil,zero_mul];exact .exactT (.refl _)
  | cons x l ih =>
    rw [List.length_cons,Nat.succ_mul,add_comm,pack,List.flatMap_cons,← pack,table_cons,
      List.reverse_append,List.append_assoc]
    exact (field (h x (by simp)) _ _).trans (ih (fun y hy => h y (by simp [hy])) _)
def time (n w : ℕ) := n*per w+(n*(w+1)+1+1)
theorem execute (l : List ℚ) (h : ∀ x ∈ l, Fits w (rep x)) :
    Within step (time l.length w) (.next w (pack l) []) (.done w (table w l)) := by
  have g := fields l h []
  have v := flipT w (table w l).reverse []
  rw [List.append_nil] at g
  rw [List.length_reverse,table_length,List.reverse_reverse,List.append_nil] at v
  exact g.trans (.cons rfl v)
end GraphRegularity.Gate.Compact
