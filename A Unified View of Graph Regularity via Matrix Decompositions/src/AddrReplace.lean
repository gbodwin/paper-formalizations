import AddrApply
namespace GraphRegularity.Gate.Addr
open Machine
inductive Replace where
  | skip (k : ℕ) (m d a : Store)
  | swap (m d a : Store)
  | back (m a : Store)
  | done (m : Store)
deriving Repr
def replace : Replace → Option Replace
  | .skip (k+1) (.inl z::m) d a => some (.skip k m d (.inl z::a))
  | .skip (k+1) (.inr u::m) d a => some (.skip (k+1) m d (.inr u::a))
  | .skip 0 m d a => some (.swap m d a)
  | .swap m [] a => some (.back m a)
  | .swap (_::m) (x::d) a => some (.swap m d (x::a))
  | .back m (x::a) => some (.back (x::m) a)
  | .back m [] => some (.done m)
  | _ => none
theorem digitsT (w x y k : ℕ) (m d a : Store) :
    Trace replace w (.skip (k+1) (digits w x y ++ m) d a)
      (.skip (k+1) m d ((digits w x y).reverse ++ a)) := by
  induction w generalizing x y a with
  | zero => exact .refl _
  | succ w ih =>
    simp only [digits,List.cons_append,List.reverse_cons,List.append_assoc]
    exact .cons rfl (ih _ _ _)
theorem skipT (w : ℕ) (xs : List ℚ) (m d a : Store) :
    Trace replace (xs.length*(w+1)) (.skip xs.length (table w xs ++ m) d a)
      (.skip 0 m d ((table w xs).reverse ++ a)) := by
  induction xs generalizing a with
  | nil => rw [List.length_nil,zero_mul]; exact .refl _
  | cons x xs ih =>
    rw [List.length_cons,show (xs.length+1)*(w+1) = w+(xs.length*(w+1)+1) by ring]
    simp only [table_cons,record,List.reverse_append,List.reverse_cons,
      List.append_assoc,List.singleton_append]
    exact (digitsT _ _ _ _ _ _ _).trans (.cons rfl (ih _))
theorem swapT (m u d a : Store) (h : u.length = d.length) :
    Trace replace (d.length+1) (.swap (u ++ m) d a)
      (.back m (d.reverse ++ a)) := by
  induction d generalizing u a with
  | nil =>
    simp only [List.length_nil,List.length_eq_zero_iff] at h
    subst u
    exact .cons rfl (.refl _)
  | cons x d ih =>
    cases u with
    | nil => simp at h
    | cons _ u =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
      exact .cons rfl (ih _ _ h)
theorem backT (m a : Store) :
    Trace replace (a.length+1) (.back m a) (.done (a.reverse ++ m)) := by
  induction a generalizing m with
  | nil => exact .cons rfl (.refl _)
  | cons _ _ ih =>
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _)

def replaceTime (w i j : ℕ) := i*(w+1)+((j*(w+1)+1+(j*(w+1)+i*(w+1)+1))+1)
theorem replaceT (w : ℕ) (xs : List ℚ) (u d m : Store) (h : u.length = d.length) (j : ℕ)
    (hd : d.length = j*(w+1)) :
    Trace replace (replaceTime w xs.length j)
      (.skip xs.length (table w xs ++ (u ++ m)) d [])
      (.done (table w xs ++ (d ++ m))) := by
  have p := skipT w xs (u ++ m) d []
  rw [List.append_nil] at p
  have q := swapT m u d (table w xs).reverse h
  rw [hd] at q
  have t := backT m (d.reverse ++ (table w xs).reverse)
  rw [List.reverse_append,List.reverse_reverse,List.reverse_reverse,List.append_assoc,
    List.length_append,List.length_reverse,List.length_reverse,table_length,hd] at t
  exact p.trans (.cons rfl (q.trans t))
end GraphRegularity.Gate.Addr
