import Pump
namespace ShortcutRAM.Components
open GreedyShortcuts ChainCoverFlow ChainCoverFlow.SparseInput DirectedPaths CanonicalSegments ChainUnion ChainCover
open LinearDistancePreservers.ConsistentTiebreaking
variable {n ell a b : ℕ} {es ds : List (ℕ × ℕ)} {s t : Fin n} {xs : List ℕ}

open WordRAM WordCodec PriceInput

/-- Procedure zero on the copied bank. Identical output convention to WordRAM.run. -/
def boot (w : ℕ) (prog : WordRAM.Program) (len : ℕ) (mem : ℕ → ℕ) (fuel : ℕ) :=
  match WordRAM.exec w prog (fun _ => false) fuel (.call 0 0 [.const len])
      { mem := mem, regs := fun _ => 0, pos := 0 } with
  | none => none
  | some (_, st, c) => some ((List.range (st.regs 0)).map st.mem, c)

def dispatch (solver : WordRAMCostedSolver) (m : Mem) (out : DecodedCover) (work : ℕ) :=
  let w := wordSize (10*(solver.wordConstant+1)) (tape m)
  let buffer := pump w m (extent m)
  ∃ fuel steps, boot w (completeNativeCoverProgram solver) (extent m) buffer.1 fuel =
    some (decodedCoverWords out,steps) ∧ work=buffer.2+steps

theorem dispatch_of_run {solver : WordRAMCostedSolver} {m : Mem} {out : DecodedCover} {steps : ℕ}
    (h : RunsTo (wordSize (10*(solver.wordConstant+1)) (tape m)) (completeNativeCoverProgram solver)
      (tape m) (fun _ => false) (decodedCoverWords out) steps) :
    dispatch solver m out (16*(1+(tape m).length)+steps) := by
  obtain ⟨fuel,run⟩ := h
  have len : (tape m).length=extent m := by simp [tape,extent]
  unfold dispatch
  dsimp only
  rw [pump_exact _ (by omega),←len]
  exact ⟨fuel,steps,run,rfl⟩

/-- The public interface takes an array of pairs. The list view only describes its graph. -/
def FromRecords (solver : WordRAMCostedSolver) (n ell : ℕ) (input : Records)
    (out : DecodedCover) (work : ℕ) :=
  let r := transform n ell input
  ∃ k, dispatch solver r.1 out k ∧ work=r.2+k

theorem from_via {solver : WordRAMCostedSolver} {out : DecodedCover} {work : ℕ}
    (v : Via solver n ell es out work) : FromRecords solver n ell es.toArray out work := by
  obtain ⟨steps,h,e⟩ := v
  exact ⟨_,dispatch_of_run h,by rw [e,Nat.add_assoc]⟩

theorem lemma56 (flow : MinCostFlow.MinCostFlowStatement) :
    ∃ (solver : WordRAMCostedSolver) (W : ℕ → ℕ), AlmostLinearWork W ∧
    ∀ n ell (input : Records), InRange n input.toList → 0 < ell → ell ≤ n →
      ∃ out work, FromRecords solver n ell input out work ∧
        out.Realizes input.toList n ell ∧ work ≤ W input.size := by
  obtain ⟨solver,W,h,run⟩ := directed_almostLinear flow
  refine ⟨solver,W,h,?_⟩
  intro n ell input ok pos le
  obtain ⟨out,cost,hv,r,b⟩ := run n ell input.toList ok pos le
  refine ⟨out,cost,?_,r,by simpa only [Array.length_toList] using b⟩
  simpa only [Array.toArray_toList] using from_via hv

end ShortcutRAM.Components
