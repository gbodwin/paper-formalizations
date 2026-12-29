import Spanning.Ports

namespace Spanning.Random.Port
open Sampling Sampling.Machine
variable {n : ℕ} {A : Type}

def bin (M : Machine n) (L : ℕ) (next : ℕ → Port n A) :=
  toss (M.massAt L) fun z => next (readBin M L z)

def trial (d : Vertex n → ℕ) (M : Machine n) (b i : ℕ) (next : Edge n → Port n A)
    (again restart : Port n A) : Port n A :=
  let p := M.store.index i
  toss p.count fun z =>
    let x := p.slot z
    toss (2^(i+1)) fun t =>
      if t < d x then
        item x (d x) fun e =>
          toss (countEnds M b e) fun k => if k < 1 then next e else restart
      else again

theorem trial_eq (I : Input n) (M : Machine n) (b i : ℕ) (next : Edge n → Port n A)
    (again restart : Port n A) :
    eval I (trial I.degree M b i next again restart) =
      row I M b i (fun e => eval I (next e)) (eval I again) (eval I restart) := by
  simp only [trial,row,toss_eq,apply_ite (eval I),item_eq,orient]

def atBin (d : Vertex n → ℕ) (M : Machine n) (b L : ℕ) (next : Edge n → ℕ → Port n A) :
    ℕ → ℕ → Port n A
| 0, _ => halt none
| t+1, i =>
  let retry := atBin d M b L next t
  trial d M b i (fun e => next e t) (retry i) (bin M L retry)

theorem atBin_eq (I : Input n) (M : Machine n) (b L : ℕ)
    (next : Edge n → ℕ → Port n A) (t i : ℕ) :
    eval I (atBin I.degree M b L next t i) =
      runAt I M b L (fun e s => eval I (next e s)) t i := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [atBin,runAt,trial_eq]
    simp only [bin,toss_eq,ih,newBin]

def sample (d : Vertex n → ℕ) (M : Machine n) (b L : ℕ) :
    (k : ℕ) → ((Fin k → Edge n) → ℕ → Port n A) → ℕ → Port n A
| 0, next, t => next Fin.elim0 t
| k+1, next, t =>
  bin M L (atBin d M b L
    (fun e => sample d M b L k (fun w => next (Lottery.push e w))) t)

theorem sample_eq (I : Input n) (M : Machine n) (b L k : ℕ)
    (next : (Fin k → Edge n) → ℕ → Port n A) (t : ℕ) :
    eval I (sample I.degree M b L k next t) =
      batch I M b L k (fun w s => eval I (next w s)) t := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [sample,batch,bin,toss_eq,draw,newBin]
    simp only [atBin_eq,ih]

end Spanning.Random.Port
