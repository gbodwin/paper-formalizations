import PartSeed
namespace GraphRegularity.Gate.Trial.Partition
open Machine Addr Cost
variable {n b U κ k : ℕ} {A : MatrixQ n} {C ε : ℚ}
variable {α : Type} {o : Weak.Port α} {q : OracleQ n}
namespace Branch
inductive State (α : Type) where
  | mask (n u k : ℕ) (t m : Store) (a b : Grid) (d : Store) (z : Bool)
  | decideAt (n k : ℕ) (t m : Store) (a b : Grid) (d : Store) (skip : Bool)
  | splitAt (n k u : ℕ) (t m : Store) (a b : Grid) (d : Store)
  | restore (n k u : ℕ) (t m : Store) (a b : Grid) (d : Store)
  | active (t : Store) (s : Weak.Outer α)
  | emit (s : GraphOut.State α)
variable (o : Weak.Port α)
def step : State α → Option (State α)
  | .mask (n+1) u k t m a b d z => some (.mask n (u+1) k t m (some true::a) (some true::b) d z)
  | .mask 0 u k t m a b d z => some (.decideAt u k t m a b d z)
  | .decideAt n k t m a b d z =>
    some (if z || k == 0 then  .emit (.run (.trivial n k t m a b d)) else .splitAt n k 0 t m a b d)
  | .splitAt (n+1) (k+1) u t m a b d => some (.splitAt n k (u+1) t m a b d)
  | .splitAt 0 0 u t m a b d => some (.emit (.run (.singletons u t m a b d)))
  | .splitAt (n+1) 0 u t m a b d => some (.restore (n+1) 0 u t m a b d)
  | .restore n k (u+1) t m a b d => some (.restore (n+1) (k+1) u t m a b d)
  | .restore n k 0 t m a b d => some (.active t (Weak.start α n k m a b d))
  | .active t s =>
    match Weak.advance o s with
    | some y => some (.active t y)
    | none => match s with
      | .done n m a b d => some (.emit (.run (.active t (.done n m a b d))))
      | _ => none
  | .emit s => (GraphOut.step o s).map .emit
  | _ => none
variable (t m : Store) (a b : Grid) (d : Store)
theorem restore (n k u : ℕ) :
    Within (step o) (u+1) (.restore n k u t m a b d)
      (.active t (Weak.start α (u+n) (u+k) m a b d)) := by
  induction u generalizing n k with
  | zero => simp only [zero_add]; exact .one rfl
  | succ u ih =>
    rw [Nat.succ_add u n,Nat.succ_add u k]
    exact .cons rfl (ih _ _)
theorem scan {n k : ℕ} (u : ℕ) (h : k ≤ n) :
    Within (step o) k (.splitAt n k u t m a b d) (.splitAt (n-k) 0 (k+u) t m a b d) := by
  induction k generalizing n u with
  | zero => simp only [Nat.sub_zero,zero_add]; exact .exactT (.refl _)
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Nat.succ_add k u,Nat.succ_sub_succ_eq_sub]
      exact .cons rfl (ih _ (Nat.le_of_succ_le_succ h))
theorem enter {n k : ℕ} (h : k < n) :
    Within (step o) (k+(k+1+1)) (.splitAt n k 0 t m a b d)
      (.active t (Weak.start α n k m a b d)) := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show n-k ≠ 0 by omega)
  have u := scan o t m a b d 0 h.le
  rw [hj] at u
  have g := restore o t m a b d (j+1) 0 k
  rw [show k+(j+1) = n by omega] at g
  exact u.trans (.cons rfl g)

theorem masks (n u k : ℕ) (z : Bool) :
    let p := List.replicate n (some true)
    Within (step o) (n+1) (.mask n u k t m a b d z)
      (.decideAt (n+u) k t m (p++a) (p++b) d z) := by
  intro p
  induction n generalizing u a b with
  | zero => simp only [Nat.zero_add];exact .one rfl
  | succ n ih =>
    unfold p
    rw [Nat.succ_add n u,List.replicate_add,List.append_assoc,List.append_assoc]
    exact .cons rfl (ih _ _ _)
end Branch
end GraphRegularity.Gate.Trial.Partition
