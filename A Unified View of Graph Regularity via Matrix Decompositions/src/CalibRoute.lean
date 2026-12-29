import CalibRun
namespace GraphRegularity.Gate.Calib.Route
open Machine Addr
inductive State (α : Type) where
  | prep (a b : Grid) (d : Store) (s : Calib.State)
  | decideAt (n k : ℕ) (t m : Store) (a b : Grid) (d : Store) (skip : Bool)
  | splitAt (n k u : ℕ) (t m : Store) (a b : Grid) (d : Store)
  | restore (n k u : ℕ) (t m : Store) (a b : Grid) (d : Store)
  | trivial (n k : ℕ) (t m : Store) (a b : Grid) (d : Store)
  | singletons (n : ℕ) (t m : Store) (a b : Grid) (d : Store)
  | active (t : Store) (s : Blocks.Loop.State α)
variable {α : Type} (o : Weak.Port α)
def step : State α → Option (State α)
  | .prep a b d s =>
    match Calib.step s with
    | some y => some (.prep a b d y)
    | none => match s with
      | .done n k t m z => some (.decideAt n k t m a b d z)
      | _ => none
  | .decideAt n k t m a b d z =>
    some (if z || k == 0 then .trivial n k t m a b d else .splitAt n k 0 t m a b d)
  | .splitAt (n+1) (k+1) u t m a b d => some (.splitAt n k (u+1) t m a b d)
  | .splitAt 0 0 u t m a b d => some (.singletons u t m a b d)
  | .splitAt (n+1) 0 u t m a b d => some (.restore (n+1) 0 u t m a b d)
  | .restore n k (u+1) t m a b d => some (.restore (n+1) (k+1) u t m a b d)
  | .restore n k 0 t m a b d => some (.active t (Blocks.Loop.start α n k m a b d))
  | .active t s => (Blocks.Loop.step o s).map (.active t)
  | _ => none
variable (t m : Store) (a b : Grid) (d : Store)
theorem restore (n k u : ℕ) :
    Within (step o) (u+1) (.restore n k u t m a b d)
      (.active t (Blocks.Loop.start α (u+n) (u+k) m a b d)) := by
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
      (.active t (Blocks.Loop.start α n k m a b d)) := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show n-k ≠ 0 by omega)
  have u := scan o t m a b d 0 h.le
  rw [hj] at u
  have g := restore o t m a b d (j+1) 0 k
  rw [show k+(j+1) = n by omega] at g
  exact u.trans (.cons rfl g)
end GraphRegularity.Gate.Calib.Route
