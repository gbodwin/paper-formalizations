import TagStack
namespace GraphRegularity.Occ.Stack.Tag

def agree (x : List Bool) (ys : List (List Bool)) := ys.map fun y => decide (x=y)
def matchBits (x : List Bool) (ys : List (List Bool)) := (agree x ys).map some

theorem pairRun (p c r o : Tape) (x y : List Bool) (h : x.length = y.length) :
    move^[2*x.length+2] ⟨.cmp true,row x ++ p,row y ++ c,r,[],o⟩ =
    ⟨.cmp true,row x ++ p,c,(row y).reverse ++ r,[],some (decide (x=y))::o⟩ := by
  have e : 2*x.length+2 = 1+(x.reverse.length+(1+x.length)) := by
    rw [List.length_reverse]; omega
  rw [e,Function.iterate_add_apply,Function.iterate_add_apply,Function.iterate_add_apply,
     cmpRun _ _ _ _ _ _ _ _ h,Function.iterate_one,move,List.append_nil,restoreRun,move]
  simp [row]

theorem scanRun (p r o : Tape) (x : List Bool) (ys : List (List Bool))
    (h : ∀ y ∈ ys, y.length = x.length) :
    move^[ys.length*(2*x.length+2)] ⟨.cmp true,row x ++ p,tape ys,r,[],o⟩ =
    ⟨.cmp true,row x ++ p,[],(tape ys).reverse ++ r,[],(matchBits x ys).reverse ++ o⟩ := by
  induction ys generalizing r o with
  | nil => simp [matchBits,agree,tape]
  | cons y ys ih =>
    have t : tape (y::ys) = row y ++ tape ys := by simp [tape]
    rw [List.length_cons,Nat.succ_mul,t,Function.iterate_add_apply,
      pairRun _ _ _ _ _ _ (h y (by simp)).symm,ih _ _ (fun z hz => h z (by simp [hz]))]
    simp [matchBits,agree]

theorem tape_len (w : ℕ) (ys : List (List Bool)) (h : ∀ y ∈ ys, y.length = w) :
    (tape ys).length = ys.length*(w+1) := by
  induction ys with
  | nil => simp [tape]
  | cons y ys ih =>
    have t : tape (y::ys) = row y ++ tape ys := by simp [tape]
    rw [t,List.length_append,ih (fun a ha => h a (by simp [ha])),List.length_cons,Nat.succ_mul]
    simp [row,h y (by simp),add_comm]

def cost (n w : ℕ) := n*(2*w+2)+w+n*(w+1)+4

theorem nextRun (p o : Tape) (x : List Bool) (ys : List (List Bool))
    (h : ∀ y ∈ ys, y.length = x.length) :
    move^[cost ys.length x.length] ⟨.next,row x ++ p,tape ys,[],[],o⟩ =
    ⟨.next,p,tape ys,[],[],(row (agree x ys)).reverse ++ o⟩ := by
  have e : cost ys.length x.length =
      1+((tape ys).reverse.length+(1+(x.length+(1+ys.length*(2*x.length+2))))) + 1 := by
    rw [List.length_reverse,tape_len _ _ h]; unfold cost; omega
  have a : move ⟨.next,row x ++ p,tape ys,[],[],o⟩ =
      ⟨.cmp true,row x ++ p,tape ys,[],[],o⟩ := by cases x <;> rfl
  rw [e,Function.iterate_succ_apply,a,Function.iterate_add_apply,Function.iterate_add_apply,
    Function.iterate_add_apply,Function.iterate_add_apply,Function.iterate_add_apply,
    scanRun _ _ _ _ _ h,Function.iterate_one,move,discardRun,move,
    List.append_nil,rewindRun,move]
  simp [row,matchBits]

end GraphRegularity.Occ.Stack.Tag
