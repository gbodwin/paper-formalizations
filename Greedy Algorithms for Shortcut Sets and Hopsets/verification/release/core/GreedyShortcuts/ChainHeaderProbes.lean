import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-! An equal-length serialized chain list can hide a nontrivial chain.
The model counts individual input-word reads in deterministic evaluations. -/

namespace GreedyShortcuts.ChainHeaderProbes

open Finset

inductive Reader (Address Result : Type) where
  | done (value : Result)
  | read (address : Address) (next : ℕ → Reader Address Result)

variable {Address Result : Type}

def Reader.run (words : Address → ℕ) : Reader Address Result → Result × List Address
  | .done value => (value, [])
  | .read address next =>
    let result := (next (words address)).run words
    (result.1, address :: result.2)

/-- For deterministic reads, agreeing on the observed input words
preserves the output along the observed execution. -/
theorem Reader.output_eq_of_agree (program : Reader Address Result)
    (old new : Address → ℕ)
    (hAgree : ∀ a ∈ (program.run old).2, old a = new a) :
    (program.run old).1 = (program.run new).1 := by
  induction program with
  | done value => rfl
  | read address next ih =>
    have hWord := hAgree address (by simp [Reader.run])
    simp only [Reader.run, ← hWord]
    exact ih (old address) (fun a ha => hAgree a (by simp [Reader.run,ha]))

/-- One header and four words per pair of slots. -/
abbrev WordAddress (m : ℕ) := Option (Fin m × Fin 4)

def pairWords {m : ℕ} (i : Fin m) (merged : Bool) (j : Fin 4) : ℕ :=
  if merged then
    match j.val with
    | 0 => 2
    | 1 => 6*i.val
    | 2 => 6*i.val+5
    | _ => 0
  else
    match j.val with
    | 0 => 1
    | 1 => 6*i.val
    | 2 => 1
    | _ => 6*i.val+5

/-- The baseline has two singleton slots per block. A marked block
changes only to one two-vertex slot and one empty slot. -/
def inputWords {m : ℕ} (mark : Option (Fin m)) : WordAddress m → ℕ
  | none => 2*m
  | some (i,j) => pairWords i (decide (mark = some i)) j

private def observedBlocks {m : ℕ} (trace : List (WordAddress m)) : Finset (Fin m) :=
  (trace.filterMap (fun a => a.map Prod.fst)).toFinset

/-- If every single-block change must change the output, the baseline
execution reads at least one word from every four-word block. -/
theorem read_count_of_distinguishing_blocks {m : ℕ} (program : Reader (WordAddress m) Result)
    (hDifferent : ∀ i : Fin m,
      (program.run (inputWords none)).1 ≠ (program.run (inputWords (some i))).1) :
    m ≤ (program.run (inputWords none)).2.length := by
  let trace := (program.run (inputWords none)).2
  have hFull : observedBlocks trace = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    by_contra hMiss
    apply hDifferent i
    apply Reader.output_eq_of_agree
    intro address hRead
    cases address with
    | none => rfl
    | some addr =>
      obtain ⟨a,j⟩ := addr
      have hNe : i ≠ a := by
        intro hEq
        subst a
        apply hMiss
        exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨some (i,j),hRead,rfl⟩)
      simp [inputWords,hNe]
  have hCount : (observedBlocks trace).card ≤ trace.length :=
    (List.toFinset_card_le _).trans (List.length_filterMap_le _ _)
  simpa [hFull] using hCount

/-- For the prescribed within-chain output, the all-singleton
instance has no output while each possible hidden pair needs an edge. -/
theorem empty_output_read_lower_bound {m : ℕ}
    (program : Reader (WordAddress m) (Finset (ℕ × ℕ)))
    (hEmpty : (program.run (inputWords none)).1 = ∅)
    (hRequired : ∀ i : Fin m,
      (6*i.val,6*i.val+5) ∈ (program.run (inputWords (some i))).1) :
    2*m ≤ 2*(program.run (inputWords none)).2.length := by
  apply Nat.mul_le_mul_left 2
  apply read_count_of_distinguishing_blocks
  intro i hEqual
  have hEdge := hRequired i
  rw [← hEqual, hEmpty] at hEdge
  exact Finset.notMem_empty _ hEdge

end GreedyShortcuts.ChainHeaderProbes
