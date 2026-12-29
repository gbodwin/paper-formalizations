import Spanning.Meter

namespace Spanning.Memory.Meter
open Sampling Sampling.Machine Random
variable {n : ℕ} {A : Type}

def bin (M : Machine n) (L : ℕ) (next : ℕ → Meter n A) :=
  toss (M.massAt L) fun z => next (readBin M L z)

def trial (d : Vertex n → ℕ) (M : Machine n) (b i : ℕ) (next : Edge n → Meter n A)
    (again restart : Meter n A) : Meter n A :=
  let p := M.store.index i
  toss p.count fun z =>
    let x := p.slot z
    toss (2^(i+1)) fun t =>
      if t < d x then
        item x (d x) fun e =>
          toss (countEnds M b e) fun k => if k < 1 then next e else restart
      else again

def atBin (d : Vertex n → ℕ) (M : Machine n) (b L : ℕ) (next : Edge n → ℕ → Meter n A) :
    ℕ → ℕ → Meter n A
| 0, _ => halt none
| t+1, i =>
  let retry := atBin d M b L next t
  trial d M b i (fun e => next e t) (retry i) (bin M L retry)

def sweep (d : Vertex n → ℕ) (m : Machine n) (b L : ℕ)
    (next : Option (Edge n) → ℕ → Meter n A) : ℕ → Option (Edge n) → ℕ → Meter n A
| 0, x, t => next x t
| k+1, x, t =>
  bin m L (atBin d m b L (fun e => sweep d m b L next k (observe m b x e)) t)

theorem erase_bin (m : Machine n) (L : ℕ) (next : ℕ → Meter n A) :
    erase (bin m L next) = Port.bin m L (fun i => erase (next i)) := by
  rw [bin,toss_eq,Port.bin]

theorem erase_trial (d : Vertex n → ℕ) (m : Machine n) (b i : ℕ)
    (next : Edge n → Meter n A) (again restart : Meter n A) :
    erase (trial d m b i next again restart) =
    Port.trial d m b i (fun e => erase (next e)) (erase again) (erase restart) := by
  simp only [trial,Port.trial,toss_eq,item_eq,apply_ite erase]

theorem erase_at (d : Vertex n → ℕ) (m : Machine n) (b L : ℕ)
    (next : Edge n → ℕ → Meter n A) (t i : ℕ) :
    erase (atBin d m b L next t i) =
      Port.atBin d m b L (fun e u => erase (next e u)) t i := by
  induction t generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [atBin,Port.atBin,erase_trial,erase_bin]
    simp only [ih]

theorem erase_sweep (d : Vertex n → ℕ) (m : Machine n) (b L : ℕ)
    (next : Option (Edge n) → ℕ → Meter n A) (k : ℕ) (x : Option (Edge n)) (t : ℕ) :
    erase (sweep d m b L next k x t) =
      online d m b L (fun e u => erase (next e u)) k x t := by
  induction k generalizing t x with
  | zero => rfl
  | succ k ih =>
    rw [sweep,online,erase_bin]
    simp only [erase_at,ih]

end Spanning.Memory.Meter
