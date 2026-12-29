import KeyOuter
namespace GraphRegularity.Gate.Blocks
variable {n : ℕ}
theorem many (xs ys : List Tape) (d : Rows) (hx : ∀ x ∈ xs, x.length = n)
    (hy : ∀ y ∈ ys, y.length = n) :
    Trace step (xs.length * per n ys.length + 1)
      (.next (rows xs) (rows ys) d)
      (.done (rows ys) (xs.reverse.flatMap (both ys.reverse) ++ d)) := by
  induction xs generalizing d with
  | nil =>
    rw [List.length_nil,zero_mul]
    exact .cons rfl (.refl _)
  | cons x xs ih =>
    rw [List.reverse_cons,List.flatMap_append,List.flatMap_singleton,List.append_assoc,
      List.length_cons,Nat.succ_mul,Nat.add_comm (xs.length * _),Nat.add_assoc]
    exact (once x (rows xs) d ys (hx _ (by simp)) hy).trans (ih _ (by simp_all))
def time (n k : ℕ) := Copy.time (k*(n+1)) + (k*per n k+1+1)
def begin (g : Rows) := State.begin (.flip g [] [])
theorem schedule (P : Occ.Part (Fin n)) :
    Trace step (time n P.k) (begin (Occ.Stack.encodePart P))
      (.done (Occ.Stack.encodePart P) (requests P)) := by
  let l := (Occ.Stack.code P).reverse
  have h : ∀ x ∈ l, x.length = n := by simp [l,Occ.Stack.code]
  have hl : l.length = P.k := by simp [l,Occ.Stack.code]
  have p := (Copy.clone (rows l)).lift (g := step) State.begin
    (by intro i j e; simp only [step,e])
  have q := many l l [] h h
  rw [len l h,hl] at p
  rw [hl,List.append_nil,show l.reverse = Occ.Stack.code P by simp [l],← all,ordered] at q
  exact p.trans (.cons rfl q)
end GraphRegularity.Gate.Blocks
