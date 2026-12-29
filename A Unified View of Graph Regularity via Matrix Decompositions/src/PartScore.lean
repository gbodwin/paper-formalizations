import PartPool
namespace GraphRegularity.Gate.Trial.Partition.Looped
open Machine Addr Cost Handoff
variable {n k U κ : ℕ} {ε : ℚ} {g : Fin n → Fin n → Bool}
variable {V : Type} [DecidableEq V]
def count (n a : ℕ) := 2^a*(n+1)
def time (n a : ℕ) := Box.join (cost n a) (Run.duration n (count n a))
def fallback (i j : Bool) := pad ▷▷ Handoff.score i j
def result (g : Fin n → Fin n → Bool) (i j : Bool) :=
  (TableRun.scan (graphQ g) (halves i n) j (TableRun.padList (graphQ g) (Key.vs n))).1
theorem candidates (g : Fin n → Fin n → Bool) :
    (TableRun.padList (graphQ g) (Key.vs n)).length = count n (active g) := by
  simp [TableRun.padList,List.length_flatMap,TableRun.all_length,count,active,flags]
theorem fallbackT (g : Fin n → Fin n → Bool) (i j : Bool) :
    (fallback i j).Runs (time n (active g)) (feed g) (Handoff.answer i g (result g i j)) := by
  have z := Run.close (Key.vs n) (List.nodup_finRange _) (Key.Finish.fullList _) g i j
    (TableRun.padList (graphQ g) (Key.vs n))
  dsimp only at z
  rw [candidates,show (Key.vs n).length=n by simp [Key.vs]] at z
  exact (padT g).seqT (Q:=Handoff.score i j) ⟨_,z,rfl,rfl⟩
end GraphRegularity.Gate.Trial.Partition.Looped
