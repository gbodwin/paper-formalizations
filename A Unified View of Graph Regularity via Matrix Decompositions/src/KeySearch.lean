import KeyExact
namespace GraphRegularity.Gate.Key.Search
inductive State where
  | next (x : Tape) (u r : Rows)
  | cmp (x a : Tape) (u r : Rows) (ok : Bool)
  | back (x a : Tape) (u r : Rows) (ok : Bool)
  | flush (x : Tape) (u r : Rows) (ans : Bool)
  | done (x : Tape) (t : Rows) (ans : Bool)
deriving Repr
def step : State → Option State
  | .next x [] r => some (.flush x [] r false)
  | .next x (v::u) r => some (.cmp x [] (v::u) r true)
  | .cmp (i::x) a (some j::u) r ok => some (.cmp x (i::a) u (some j::r) (ok && i == j))
  | .cmp [] a (none::u) r ok => some (.back [] a u (none::r) ok)
  | .back x (i::a) u r ok => some (.back (i::x) a u r ok)
  | .back x [] u r true => some (.flush x u r true)
  | .back x [] u r false => some (.next x u r)
  | .flush x u (v::r) b => some (.flush x (v::u) r b)
  | .flush x u [] b => some (.done x u b)
  | _ => none
variable (x y a : Tape) (u r : Rows) (ok : Bool)
theorem cmpT (h : x.length = y.length) :
    Trace step (x.length+1) (.cmp x a (row y ++ u) r ok)
      (.back [] (x.reverse ++ a) u ((row y).reverse ++ r) (ok && decide (x = y))) := by
  induction x generalizing a r ok y with
  | nil => cases y <;> simp [row] at h ⊢; exact .cons rfl (.refl _)
  | cons i x ih =>
    cases y with
    | nil => simp at h
    | cons j y =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      have t := ih y (i::a) (some j::r) (ok && i == j) h
      simp only [List.length_cons,List.cons.injEq,show decide (i = j ∧ x = y) = (i == j && decide (x = y)) by apply Bool.eq_iff_iff.mpr; simp,
        List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append,
        row,List.map_cons,Bool.and_assoc] at t ⊢
      exact .cons rfl t
theorem backT :
    Trace step (a.length+1) (.back x a u r ok)
      (if ok then .flush (a.reverse ++ x) u r true else .next (a.reverse ++ x) u r) := by
  induction a generalizing x with
  | nil => cases ok <;> exact .cons rfl (.refl _)
  | cons i a ih =>
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _)
theorem flushT :
    Trace step (r.length+1) (.flush x u r ok) (.done x (r.reverse ++ u) ok) := by
  induction r generalizing u with
  | nil => exact .cons rfl (.refl _)
  | cons _ _ ih =>
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _)
theorem one (h : x.length = y.length) :
    Trace step (x.length+1+(x.length+1)+1) (.next x (row y ++ u) r)
      (if x = y then .flush x u ((row y).reverse ++ r) true
        else .next x u ((row y).reverse ++ r)) := by
  have p := cmpT x y [] u r true h
  rw [List.append_nil,Bool.true_and] at p
  have q := backT [] x.reverse u ((row y).reverse ++ r) (decide (x = y))
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse,decide_eq_true_eq] at q
  have e : step (.next x (row y ++ u) r) = some (.cmp x [] (row y ++ u) r true) := by
    cases y <;> rfl
  exact .cons e (p.trans q)
end GraphRegularity.Gate.Key.Search
