import AddrExchange
namespace GraphRegularity.Gate.Addr.Weak
open Machine Occ.Word
variable {α : Type} (o : Port α) (r : Bank) (g : Grid)
theorem backT (a b : Store) :
    Trace (move o) (a.length+1) (.back r g a b) (.out r g (a.reverse ++ b)) := by
  induction a generalizing b with
  | nil => exact .cons rfl (.refl _)
  | cons x a ih =>
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _)
theorem signT (z : Bool) (w x y : ℕ) (b : Store) :
    Trace (move o) (w+1) (.abs r g (digits w x y ++ [.inl z]) b)
      (.back r g ((digits w x y).reverse ++ b) [.inl false]) := by
  induction w generalizing x y b with
  | zero => exact .cons rfl (.refl _)
  | succ w ih =>
    simp only [digits,List.cons_append,List.reverse_cons,List.append_assoc]
    exact .cons rfl (ih _ _ _)

theorem absT (w : ℕ) (x : ℚ) :
    Trace (move o) (w+1+(w+1)) (.abs r g (record w x) []) (.out r g (record w |x|)) := by
  have a := signT o r g (decide (x.num < 0)) w x.num.natAbs x.den []
  have b := backT o r g (digits w x.num.natAbs x.den).reverse [.inl false]
  rw [List.append_nil] at a
  rw [List.length_reverse,digits_length,List.reverse_reverse] at b
  have eq : record w |x| = digits w x.num.natAbs x.den ++ [.inl false] := by
    have h := Rat.num_nonneg.mpr (abs_nonneg x)
    unfold record
    rw [decide_eq_false (not_lt.mpr h)]
    rcases le_total 0 x with p|p
    · rw [abs_of_nonneg p]
    · simp [abs_of_nonpos p]
  rw [eq]
  exact a.trans b

theorem eraseT (m a : Store) :
    Trace (move o) (m.length+1) (.erase r m g a) (.abs r g a []) := by
  induction m with
  | nil => exact .cons rfl (.refl _)
  | cons _ _ ih => exact .cons rfl ih
def memSize (n w : ℕ) := (2+5*n)*(w+1)+n*n*(w+1)
theorem memLen {n : ℕ} (w : ℕ) (d : Data n) : (memory w d).length = memSize n w := by
  rw [memory,formatY,List.append_nil,List.length_append,table_length,lengthY,lengthM,memSize]

def scoreTime (n b : ℕ) :=
  let w := resWidth n b
  cutTime n w+saveTime w (residualOps n)+1+(memSize n w+1+(w+1+(w+1))+1)+1
theorem scoreT {n b : ℕ} (d : Data n) (h : WL.Sized b d.M) (C : Cut (Fin n)) :
    let w := resWidth n b
    Within (move o) (scoreTime n b) (.update (.done (fresh n) (reply C) (memory w d)))
      (.out (fresh n) (reply C) (record w (RefineRun.readCut d.M C).1)) := by
  intro w
  let e : Env := ⟨memory w d,reply C,[]⟩
  have u := cutT (e := e) C (d := d) (w := w) rfl rfl
  have v := WL.read_ok h C
  have g := commit u v.1 (v.2.trans (show WL.sumOps n ≤ residualOps n by
    unfold WL.sumOps residualOps edgeOps; omega))
  have z := (g []).lift (g := move o) Q.score (by intro x y t; simp only [move,t])
  rw [WL.read_value] at z
  have a := eraseT o (fresh n) (reply C) (memory w d) (record w (Machine.read d.M C))
  rw [memLen] at a
  rw [RR.qRead]
  have m := a.trans (absT o (fresh n) (reply C) w (Machine.read d.M C))
  have fix : store e (record w (Machine.read d.M C)) =
      ⟨memory w d,reply C,record w (Machine.read d.M C)⟩ := by simp [store,e]
  unfold w resWidth at fix
  rw [fix] at z
  exact .cons rfl (z.trans (.cons rfl (.exactT m)))
end GraphRegularity.Gate.Addr.Weak
