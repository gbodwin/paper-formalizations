import LinkGraph
namespace GraphRegularity.Gate.Trial.Handoff
open Machine Addr Cost
variable {n r w j k κ U : ℕ} {τ ε : ℚ} {A : MatrixQ n} {g : Fin n → Fin n → Bool}
open LearnRun
inductive Head where
  | read (w : ℕ) (s : Store)
  | skip (w : ℕ) (s : Store)
def measure : Box Store ℕ where
  S := Head
  start := .read 0
  step
    | .read w (.inr _::s) => some (.read (w+1) s)
    | .read w (.inl _::s) => some (.skip w s)
    | .skip w (_::s) => some (.skip w s)
    | _ => none
  out
    | .skip w [] => some w
    | _ => none
theorem tally (w k : ℕ) (s : Store) :
    Within measure.step (w+1) (Head.read k (record w 0++s)) (.skip (k+w) s) := by
  suffices q : ∀ (a b k : ℕ) (z : Bool), Within measure.step (w+1)
      (Head.read k (digits w a b ++ .inl z::s)) (.skip (k+w) s) by
    rw [record,List.append_assoc,List.singleton_append]
    exact q _ _ _ _
  clear k
  induction w with
  | zero => intros;exact .one rfl
  | succ w ih =>
    intro a b k z
    rw [show k+(w+1)=k+1+w by omega]
    exact .cons rfl (ih (a/2) (b/2) (k+1) z)
def headCost (w : ℕ) := (w+1)+4*(w+1)
theorem measureT (w n j : ℕ) (τ : ℚ) :
    measure.Runs (headCost w) (header w n j τ) w := by
  let s := table w [1,n,j,τ]
  have h := tally w 0 s
  rw [zero_add] at h
  have del (t : Store) : Within measure.step t.length (Head.skip w t) (.skip w []) := by
    induction t with
    | nil => exact .exactT (.refl _)
    | cons _ _ ih => exact .cons rfl ih
  have a := del s
  rw [show s.length=4*(w+1) by rw [show s=table w [1,n,j,τ] by rfl,table_length];rfl] at a
  exact ⟨_,h.trans a,rfl,rfl⟩
end GraphRegularity.Gate.Trial.Handoff
