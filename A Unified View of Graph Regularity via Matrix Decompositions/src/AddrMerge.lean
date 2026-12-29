import AddrJoin
namespace GraphRegularity.Gate.Join
open Pool TableRun
variable {V : Type} [DecidableEq V] (vs : List V) (X : Finset V)
def scanTime (n k : ℕ) := k*(2*n+3)+1
theorem scanT (ys : List (Finset V)) (l b d : Rows) :
    Trace step (scanTime vs.length ys.length)
      (.outer l (saved vs ys) b d (mask vs X))
      (.drop l ((saved vs ys).reverse ++ b)
        (Pool.input vs (ys.map fun y => X ∪ y) ++ d) (mask vs X)) := by
  induction ys generalizing b d with
  | nil =>
    rw [List.length_nil,scanTime,zero_mul,zero_add]
    exact .cons rfl (.refl _)
  | cons y ys ih =>
    let r := saved vs ys
    let t := row (mask vs (X ∪ y)).reverse
    let a := (row (mask vs y)).reverse ++ b
    have z := innerT l r b (none::d) X y vs []
    rw [List.append_nil] at z
    have q := flipT l r a (t ++ d) (mask vs X).reverse []
    rw [List.length_reverse,List.reverse_reverse,List.append_nil,
      show (mask vs X).length = vs.length by simp [mask]] at q
    have u : t ++ d = ((mask vs (X ∪ y)).reverse.map some) ++ none::d := by simp [t,row]
    rw [← u] at z
    have eq : saved vs (y::ys) = row (mask vs y) ++ r := rfl
    rw [eq,List.reverse_append,List.append_assoc,List.map_cons,inputCons,List.append_assoc,
      List.length_cons,show scanTime vs.length (ys.length+1) =
        (vs.length+1+(vs.length+1)+scanTime vs.length ys.length)+1 by unfold scanTime; ring]
    exact .cons (openRow _ _ _ _ _ _ _) ((z.trans q).trans (ih a (t ++ d)))

def per (n k : ℕ) := (n+1+(n+1)+scanTime n k+(n+1)+(k*(n+1)+1))+1
theorem once (ys : List (Finset V)) (l d : Rows) :
    Trace step (per vs.length ys.length)
      (.next (row (mask vs X) ++ l) (saved vs ys) d)
      (.next l (saved vs ys) (Pool.input vs (ys.map fun y => X ∪ y) ++ d)) := by
  let r := saved vs ys
  let t := Pool.input vs (ys.map fun y => X ∪ y) ++ d
  have a := takeT l r d [] (mask vs X)
  have b := flipT l r [] d (mask vs X).reverse []
  have c := scanT vs X ys l [] d
  have g := dropT l r.reverse t (mask vs X)
  have e := backT l [] (saved vs ys).reverse t
  have len : (mask vs X).length = vs.length := by simp [mask]
  rw [len,List.append_nil] at a
  rw [List.reverse_reverse,List.append_nil,List.length_reverse,len] at b
  rw [List.append_nil] at c
  rw [len] at g
  rw [List.length_reverse,savedSize,List.reverse_reverse,List.append_nil] at e
  exact .cons (openLeft _ _ _ _) ((((a.trans b).trans c).trans g).trans e)

theorem generated (xs ys : List (Finset V)) (d : Rows) :
    Trace step (xs.length*per vs.length ys.length+1)
      (.next (saved vs xs) (saved vs ys) d)
      (.done (saved vs ys) (Pool.input vs (merge xs ys) ++ d)) := by
  induction xs generalizing d with
  | nil =>
    rw [List.length_nil,zero_mul]
    exact .cons rfl (.refl _)
  | cons a xs ih =>
    have eq : Pool.input vs (merge (a::xs) ys) =
        Pool.input vs (merge xs ys) ++ Pool.input vs (ys.map fun y => a ∪ y) := by
      simp only [merge,List.flatMap_cons,Pool.input,List.reverse_append,List.flatMap_append]
    rw [eq,List.append_assoc,List.length_cons,Nat.succ_mul,
      add_comm (xs.length*_),add_assoc]
    exact (once vs a ys (saved vs xs) d).trans (ih _)
end GraphRegularity.Gate.Join
