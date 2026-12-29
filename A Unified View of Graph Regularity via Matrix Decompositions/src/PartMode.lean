import PartRoute
import PartScore
namespace GraphRegularity.Gate.Trial.Partition.Looped
open Machine Addr Cost Handoff
variable {n k U κ : ℕ} {ε : ℚ} {g : Fin n → Fin n → Bool}
variable {V : Type} [DecidableEq V]
variable {α : Type} {o : Weak.Port α} {q : OracleQ n}
def execute (o : Weak.Port α) (i j : Bool) :=
  route ▷▷ (Dispatch.choose (Handoff.program o i j) (fallback i j)).carry Spare
theorem executeT [NeZero n] (bin : Loops.Binary (pack (graphQ g)))
    (i j : Bool) (t : ℕ)
    (yes : (TableRun.guardDP (graphQ g)).1 = true →
      (Handoff.program o i j).Runs t (raw k κ (ε/2) (graphQ g))
        (Handoff.answer i g (Machine.select (graphQ g) (ε/2) q (order n) κ U i j).1))
    (no : (TableRun.guardDP (graphQ g)).1 = false → time n (active g) ≤ t) :
    ∃ z, (execute o i j).Runs (Box.join (overhead n) t) (data k κ ε g)
      (Handoff.answer i g (Machine.selectLoops (graphQ g) ε q (order n) κ U i j).1,z) := by
  have v := routeT bin k κ ε
  unfold execute
  unfold output at v
  cases e : (TableRun.guardDP (graphQ g)).1 with
  | true =>
    rw [ite_eq_left e] at v
    have p := (Dispatch.yes (fallback i j) (yes e)).keep
      (Sum.inl (active g,tags (flags g) (Key.vs n),Key.Finish.graph g) : Spare)
    unfold Machine.selectLoops TableRun.loopQuery TableRun.loops
    simp only [e,↓reduceIte]
    exact ⟨_,v.seqT p⟩
  | false =>
    rw [ite_eq_right (by simp [e])] at v
    have p := (Dispatch.no (Handoff.program o i j) ((fallbackT g i j).mono (no e))).keep
      (Sum.inr (k,κ,Compact.pack (Orbit.fields n (8*κ) (ε/2)),Compact.pack (Compact.matrix (graphQ g))) : Spare)
    unfold Machine.selectLoops TableRun.loopQuery TableRun.loops
    simp only [e,Bool.false_eq_true,↓reduceIte,TableRun.padQuery,Fintype.card_fin]
    exact ⟨_,v.seqT p⟩
end GraphRegularity.Gate.Trial.Partition.Looped
