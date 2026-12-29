import KeyDigits
namespace GraphRegularity.Gate.Key
open Machine
def Good (w : ℕ) (x : ℚ) := Fits w (rep x) ∧ 0 ≤ x
def per (w : ℕ) := w+1+(w+1)+(Divider.budget w+(w+1+1))+1
def packed (w : ℕ) (xs : List ℚ) := (xs.flatMap fun x => bits w ⌊x⌋₊).reverse
variable {w : ℕ} {x : ℚ}
theorem field (h : Good w x) (s : Store) (t : Tape) :
    Trace step (per w) (.next (record w x ++ s) t)
      (.next s ((bits w ⌊x⌋₊).reverse ++ t)) := by
  have u : x.num.natAbs < 2^w := h.1.1
  have v : x.den < 2^w := h.1.2
  have z : record w x ++ s = digits w x.num.natAbs x.den ++ .inl false::s := by
    simp [record,not_lt.mpr (Rat.num_nonneg.mpr h.2)]
  have a := readT s t w x.num.natAbs x.den [] []
  rw [List.append_nil,List.append_nil] at a
  have b := flipT s t (bits w x.num.natAbs).reverse (bits w x.den).reverse [] [] (by simp)
  simp only [List.reverse_reverse,List.length_reverse,size,List.append_nil] at b
  obtain ⟨q,r,hq,hr,valq,_,d⟩ := Divider.division (bits w x.num.natAbs) (bits w x.den)
    (by simp) (by rw [exactBits v]; exact x.den_pos)
  rw [size] at hq hr d
  rw [exactBits u,exactBits v,floorEq h.1 h.2] at valq
  have eq := encodeVal q
  rw [hq,valq] at eq
  have e := saveT s t q r (bits w x.den) (hq.trans hr.symm) (by simp [hq])
  rw [hq] at e
  have c := d.lift (g := step) (.run s t) (by intro i j p; simp only [step,p])
  have g : step (.next (record w x ++ s) t) = some (.take (record w x ++ s) t [] []) := by
    rw [z]; cases digits w x.num.natAbs x.den <;> rfl
  rw [z] at g
  rw [z,eq]
  exact .cons g ((a.trans b).trans (c.trans (.cons rfl e)))

theorem convert (xs : List ℚ) (h : ∀ x ∈ xs, Good w x) (t : Tape) :
    Trace step (xs.length*per w+1) (.next (table w xs) t) (.done (packed w xs ++ t)) := by
  induction xs generalizing t with
  | nil => rw [List.length_nil,zero_mul]; exact .cons rfl (.refl _)
  | cons y ys ih =>
    have a := field (h y (by simp)) (table w ys) t
    rw [table_cons,List.length_cons,Nat.succ_mul,add_comm (ys.length*_),add_assoc,
      packed,List.flatMap_cons,List.reverse_append,List.append_assoc]
    exact a.trans (ih (fun x p => h x (by simp [p])) _)
@[simp] theorem length (w : ℕ) (l : List ℚ) : (packed w l).length = l.length*w := by
  induction l with
  | nil => simp [packed]
  | cons a l ih =>
    simp only [packed,List.length_reverse,List.flatMap_cons,List.length_append,
      size,List.length_cons,Nat.succ_mul] at ih ⊢
    rw [ih,add_comm]
theorem small (h : Good w x) : ⌊x⌋₊ < 2^w := by
  rw [← floorEq h.1 h.2]
  exact lt_of_le_of_lt (Nat.div_le_self _ _) h.1.1
end GraphRegularity.Gate.Key
