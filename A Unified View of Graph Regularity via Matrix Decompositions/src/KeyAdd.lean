import KeySum
namespace GraphRegularity.Gate.Blocks.Sum
open Machine Addr Occ.Word
inductive State where
  | count (m l r : Store) (k : ℕ)
  | back (m l r : Store) (k : ℕ)
  | copy (m l r : Store) (k : ℕ)
  | put (m l r : Store) (k : ℕ)
  | run (m : Store) (s : S)
def step : State → Option State
  | .count m (.inl x::l) r k => some (.count m l (.inl x::r) (k+1))
  | .count m (.inr x::l) r k => some (.count m l (.inr x::r) k)
  | .count m [] r k => some (.back m r [] k)
  | .back m (x::l) r k => some (.back m l (x::r) k)
  | .back m [] r k => some (.copy m r [] k)
  | .copy (.inr x::m) l r k => some (.copy m l (.inr x::r) k)
  | .copy (.inl x::m) l r k => some (.put m l (.inl x::r) k)
  | .put m l (x::r) k => some (.put (x::m) (x::l) r k)
  | .put m l [] k => some (.run m (.go [program] (fresh k) ⟨l,[],[]⟩ []))
  | .run m s => (Addr.step s).map (.run m)
  | _ => none
variable (m l r : Store) (k : ℕ)
theorem skip (w a b : ℕ) :
    Trace step w (.count m (digits w a b ++ l) r k)
      (.count m l ((digits w a b).reverse ++ r) k) := by
  induction w generalizing a b r with
  | zero => exact .refl _
  | succ w ih =>
    simp only [digits,List.reverse_cons,List.append_assoc]
    exact .cons rfl (ih _ _ _)

theorem countT (w : ℕ) (xs : List ℚ) :
    Trace step (xs.length*(w+1)+1) (.count m (table w xs) r k)
      (.back m ((table w xs).reverse ++ r) [] (k+xs.length)) := by
  induction xs generalizing r k with
  | nil =>
    rw [List.length_nil,zero_mul]
    exact .cons rfl (.refl _)
  | cons x xs ih =>
    rw [table_cons,List.reverse_append,List.append_assoc,List.length_cons,Nat.succ_mul,
      show xs.length*(w+1)+(w+1)+1 = w+(xs.length*(w+1)+1+1) by omega,
      show k+(xs.length+1) = k+1+xs.length by omega,record,List.append_assoc,List.reverse_append,
      List.append_assoc]
    exact (skip m _ r k _ _ _).trans (.cons rfl (ih _ _))

theorem backT :
    Trace step (l.length+1) (.back m l r k) (.copy m (l.reverse ++ r) [] k) := by
  induction l generalizing r with
  | nil => exact .cons rfl (.refl _)
  | cons _ _ ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _)
theorem copyT (w a b : ℕ) (x : Bool) :
    let d := digits w a b ++ [.inl x]
    Trace step (w+1) (.copy (d ++ m) l r k) (.put m l (d.reverse ++ r) k) := by
  induction w generalizing a b r with
  | zero => exact .cons rfl (.refl _)
  | succ w ih =>
    simp only [digits,List.cons_append,List.reverse_cons,List.append_assoc,List.nil_append] at ih ⊢
    exact .cons rfl (ih _ _ _)
theorem putT :
    Trace step (r.length+1) (.put m l r k)
      (.run (r.reverse ++ m) (.go [program] (fresh k) ⟨r.reverse ++ l,[],[]⟩ [])) := by
  induction r generalizing m l with
  | nil => exact .cons rfl (.refl _)
  | cons _ _ ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _ _)
end GraphRegularity.Gate.Blocks.Sum
