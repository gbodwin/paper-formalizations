import LinkChoice
import LinkFallback
namespace GraphRegularity.Gate.Trial.Handoff
open Machine Addr Cost
variable {n r w j k κ U : ℕ} {τ ε : ℚ} {A : MatrixQ n} {g : Fin n → Fin n → Bool}
variable {q : OracleQ n}
def dispatch (m b : Bool) := Dispatch.choose (success m b) (fallback m b)
def toll (w : ℕ) : Option (Machine.Record n) → ℕ
  | none => fallbackCost n w
  | some R => successCost n w R.len
def chosen [NeZero n] (g : Fin n → Fin n → Bool) (ε : ℚ) (q : OracleQ n) (κ U : ℕ) :=
  (Machine.start (graphQ g) ε q (order n) κ U).1
theorem dispatchT [NeZero n] (g : Fin n → Fin n → Bool) (ε : ℚ) (q : OracleQ n)
    (k κ U : ℕ) (m b : Bool) :
    let w := wd n k κ
    let v := chosen g ε q κ U
    (dispatch m b).Runs (toll w v) (endSeek w (8*κ) (n+1) (threshold (graphQ g) ε κ) (graphQ g) v)
      (answer m g (result m b g v)) := by
  intro w v
  have hw : 0 < w := Nat.succ_pos _
  cases e : v with
  | none => exact Dispatch.no _ (fallbackT hw g _ _ m b)
  | some R =>
    have h := safe (A:=graphQ g) (τ:=threshold (graphQ g) ε κ) (q:=q) (κ:=κ) (U:=U) (r:=1) n e k
    exact Dispatch.yes _ (successT hw g R h.2.2.valid _ _ m b)
theorem graphSize (g : Fin n → Fin n → Bool) (k : ℕ) : WL.Sized k (graphQ g) := by
  intro p
  unfold graphQ
  split
  · exact WL.oneBit
  · rw [Rat.cast_zero];exact Bits.zero
theorem selectEq [NeZero n] (g : Fin n → Fin n → Bool) (ε : ℚ) (q : OracleQ n) (κ U : ℕ) (m b : Bool) :
    result m b g (chosen g ε q κ U) = (Machine.select (graphQ g) ε q (order n) κ U m b).1 := by
  simp only [Machine.select,TableRun.query,Fintype.card_fin]
  rfl
end GraphRegularity.Gate.Trial.Handoff
