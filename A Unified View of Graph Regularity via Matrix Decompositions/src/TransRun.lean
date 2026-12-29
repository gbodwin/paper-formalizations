import Transpose
namespace GraphRegularity.Occ.Stack.Tr
variable {I : Type}

def per (w n : ℕ) := w*(n+2)+w*(n+1)+3

theorem column (fs : List (Attr I)) (h : fs ≠ []) (i : I) (is : List I) (o : Tape) :
    move^[per fs.length is.length] ⟨.next,packed fs (i::is),[],o⟩ =
    ⟨.next,packed fs is,[],(row (signature fs i)).reverse ++ o⟩ := by
  have a : move ⟨.next,packed fs (i::is),[],o⟩ = ⟨.head,packed fs (i::is),[],o⟩ := by
    cases fs with
    | nil => contradiction
    | cons => rfl
  have e : per fs.length is.length =
      1+((packed fs is).reverse.length+(1+fs.length*(is.length+2)))+1 := by
    rw [List.length_reverse,packedLen]; unfold per; omega
  rw [e,Function.iterate_succ_apply,a,Function.iterate_add_apply,Function.iterate_add_apply,
    Function.iterate_add_apply,headRun,Function.iterate_one,move,List.append_nil,backRun,move]
  simp [row]

def ticks (w : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => ticks w n + per w n

theorem budget (w n : ℕ) : ticks w n ≤ 1 + n * per w n := by
  induction n with
  | zero => simp [ticks]
  | succ n ih =>
    rw [ticks,Nat.succ_mul,← add_assoc]
    have h : per w n ≤ per w (n+1) := by unfold per; gcongr <;> omega
    exact Nat.add_le_add (ih.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _)) h

theorem execute (fs : List (Attr I)) (h : fs ≠ []) (is : List I) (o : Tape) :
    move^[ticks fs.length is.length] ⟨.next,packed fs is,[],o⟩ =
    ⟨.stop,packed fs [],[],(tape (is.map (signature fs))).reverse ++ o⟩ := by
  induction is generalizing o with
  | nil =>
    cases fs with
    | nil => contradiction
    | cons => rfl
  | cons i is ih =>
    rw [List.length_cons,ticks,Function.iterate_add_apply,column _ h,ih]
    simp [tape]

end GraphRegularity.Occ.Stack.Tr
