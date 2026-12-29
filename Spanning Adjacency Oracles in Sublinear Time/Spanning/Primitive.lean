import Spanning.Program
import Spanning.TicketLaw

namespace Spanning.Random
open Finset Sampling Sampling.Machine
variable {A : Type} {m : ℕ} {n b : ℕ} {I : Input n} {M : Machine n}
    {s : State (Vertex n)}

abbrev Code (A : Type) := Program (Option A)

def pick (m : ℕ) (next : ℕ → Code A) : Code A :=
  if p : 0 < m then .ask m p next else .stop none

theorem eval_pick (loss : Option A → ℚ) (p : 0 < m) (next : ℕ → Code A) :
    Program.ideal loss (pick m next) = mean m (fun i => Program.ideal loss (next i)) := by
  rw [pick,dite_eq_left p,Program.ideal]

def countEnds (M : Machine n) (b : ℕ) (e : Edge n) :=
  let on := current M.store.table M.store.names b
  (if on e.1 then 1 else 0) + (if on e.2 then 1 else 0)

theorem ends_eq (v : Machine.Valid M I s b) (e : Edge n) :
    countEnds M b e = copies s b e := by
  obtain ⟨t,r,name,ok,_⟩ := v.data
  simp only [countEnds,← name,ok.current_iff r,copies]

def orient (M : Machine n) (b : ℕ) (e : Edge n) (yes restart : Code A) :=
  pick (countEnds M b e) fun i => if i < 1 then yes else restart

theorem orient_eq (v : Machine.Valid M I s b) (loss : Option A → ℚ)
    {e : Edge n} (he : e ∈ State.pool I.graph s b) (yes restart : Code A) :
    Program.ideal loss (orient M b e yes restart) =
      Lottery.mix (Program.ideal loss yes) (Program.ideal loss restart)
        (1/(copies s b e : ℚ)) := by
  have p := (copies_valid he).1
  rw [orient,ends_eq v,eval_pick loss p]
  simp only [apply_ite (Program.ideal loss)]
  rw [threshold_mean p,threshold_eq p,Nat.cast_one]

def newBin (M : Machine n) (L : ℕ) (next : ℕ → Code A) :=
  pick (M.massAt L) fun z => next (readBin M L z)

theorem bin_eq (v : Machine.Valid M I s b) {L : ℕ} (large : n ≤ 2^L)
    (live : (State.pool I.graph s b).Nonempty) (loss : Option A → ℚ) (next : ℕ → Code A) :
    Program.ideal loss (newBin M L next) =
      (actual v.data.group large live).mean (fun i => Program.ideal loss (next i)) := by
  rw [newBin,eval_pick loss ((v.nonempty large).mpr live)]
  exact bins_law v large live (fun i => Program.ideal loss (next i))

end Spanning.Random
