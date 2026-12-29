import RoundState
namespace GraphRegularity.Gate.Round
open Machine Addr
variable {w n : ℕ} {x : ℚ}
def per (w : ℕ) := w+1+((w+1+(Key.per w+1+(w+1+1)))+(w+1))+1
theorem divide (h : Fits w (rep x)) (s t : Store) :
    let a := (digits w x.num.natAbs x.den).reverse
    Within step (w+1+(Key.per w+1+(w+1+1)))
      (branch s t a (decide (x.num<0))) (.emit s t (bits w ⌊x⌋₊) true) := by
  intro a
  by_cases hx : x < 0
  · have z := zeroT s t a []
    rw [show a.length=w by simp [a],List.append_nil] at z
    rw [branch,decide_eq_true (Rat.num_neg.mpr hx),ite_eq_left rfl,Nat.floor_of_nonpos hx.le]
    exact z.mono (Nat.le_add_right _ _)
  · have u := restoreT s t a [.inl false]
    have l : a.reverse ++ [.inl false] = record w x := by simp [a,record,hx]
    rw [show a.length=w by simp [a],l] at u
    have v := (Key.convert (w:=w) [x] (by simp [Key.Good,h,le_of_not_gt hx]) []).lift
      (g:=step) (.run s t) (by intro i j e;simp only [step,e])
    simp only [List.length_cons,List.length_nil,zero_add,one_mul,Key.packed,table,
      List.flatMap_cons,List.flatMap_nil,List.append_nil] at v
    have f := flipT s t (bits w ⌊x⌋₊).reverse []
    rw [List.length_reverse,size,List.reverse_reverse,List.append_nil] at f
    simp only [branch,Rat.num_neg,hx,decide_false,Bool.false_eq_true,↓reduceIte]
    exact u.trans ((Within.exactT v).trans (.cons rfl f))
theorem field (h : Fits w (rep x)) (s t : Store) :
    Within step (per w) (.next (record w x ++ s) t)
      (.next s ((record w (⌊x⌋₊:ℚ)).reverse ++ t)) := by
  have a := scanT s t [] w x.num.natAbs x.den (decide (x.num<0))
  rw [List.append_nil] at a
  have c := emitT s t w ⌊x⌋₊ true
  have e : (record w (⌊x⌋₊:ℚ)).reverse ++ t =
      .inl false::((digits w ⌊x⌋₊ 1).reverse ++ t) := by
    simp [record];exact decide_eq_false (by exact_mod_cast (show ¬⌊x⌋₊ < 0 by omega))
  rw [e,record,List.append_assoc,List.singleton_append]
  refine .cons ?_ (a.trans ((divide h s t).trans c))
  cases digits w x.num.natAbs x.den <;> rfl
def clipped (x : ℚ) : ℚ := ⌊x⌋₊
theorem fields (xs : List ℚ) (h : ∀ x ∈ xs, Fits w (rep x)) (t : Store) :
    Within step (xs.length*per w) (.next (table w xs) t)
      (.next [] ((table w (xs.map clipped)).reverse ++ t)) := by
  induction xs generalizing t with
  | nil => simp only [List.length_nil,zero_mul];exact .exactT (.refl _)
  | cons x xs ih =>
    rw [List.length_cons,Nat.succ_mul,add_comm,List.map_cons,table_cons,table_cons,
      List.reverse_append,List.append_assoc]
    exact (field (h x (by simp)) _ _).trans (ih (fun a v => h a (by simp [v])) _)
def time (n w : ℕ) := n*per w+(n*(w+1)+1+1)
theorem execute (v : DistQ n) (h : ∀ i, Fits w (rep (v i))) :
    Within step (time n w) (.next (vcode w v) []) (.done (vcode w fun i => clipped (v i))) := by
  have a := fields (Addr.row v) (w:=w) (by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact h i) []
  have t := backT (table w ((Addr.row v).map clipped)).reverse []
  rw [List.reverse_reverse,List.append_nil,List.length_reverse,table_length] at t
  simp only [Addr.row,List.length_map,List.length_finRange,List.append_nil,List.map_map] at a t
  exact a.trans (.cons rfl t)
end GraphRegularity.Gate.Round
