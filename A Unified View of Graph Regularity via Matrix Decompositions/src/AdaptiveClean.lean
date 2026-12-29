import KeyTariff
namespace GraphRegularity.Gate.Blocks.Drain
open Addr
inductive State where
  | wipe (g : Rows) (m v : Store) (k : ℕ)
  | done
def step : State → Option State
  | .wipe (_::g) m v k => some (.wipe g m v k)
  | .wipe [] (_::m) v k => some (.wipe [] m v k)
  | .wipe [] [] (_::v) k => some (.wipe [] [] v k)
  | .wipe [] [] [] (k+1) => some (.wipe [] [] [] k)
  | .wipe [] [] [] 0 => some .done
  | .done => none
theorem wipe (g : Rows) (m v : Store) (k : ℕ) :
    Trace step (g.length+(m.length+(v.length+(k+1)))) (.wipe g m v k) .done := by
  induction g with
  | cons x g ih => rw [List.length_cons,Nat.succ_add]; exact .cons rfl ih
  | nil =>
    rw [List.length_nil,zero_add]
    induction m with
    | cons x m ih => rw [List.length_cons,Nat.succ_add]; exact .cons rfl ih
    | nil =>
      rw [List.length_nil,zero_add]
      induction v with
      | cons x v ih => rw [List.length_cons,Nat.succ_add]; exact .cons rfl ih
      | nil =>
        rw [List.length_nil,zero_add]
        induction k with
        | zero => exact .cons rfl (.refl _)
        | succ k ih => exact .cons rfl ih

def time (n w k : ℕ) := n*(n+1)+(Weak.memSize n w+((k*k+1)*(w+1)+(k*k+1)))
theorem exactTime {n : ℕ} (P : Occ.Part (Fin n)) (d : Data n) (w : ℕ)
    (v : Fin (P.k*P.k) → ℚ) :
    Trace step (time n w P.k)
      (.wipe (eqGrid P) (memory w d) (Sum.input w v).mem (P.k*P.k)) .done := by
  have u := wipe (eqGrid P) (memory w d) (Sum.input w v).mem (P.k*P.k)
  rw [Weak.gridLen,Weak.memLen,show (Sum.input w v).mem.length = (P.k*P.k+1)*(w+1) by
    simp [Sum.input,Sum.list]; ring] at u
  exact u
end GraphRegularity.Gate.Blocks.Drain
