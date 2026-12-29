import Spanning.WordMeter

namespace Spanning.Stage.Word.Trace
open Shuffle Random
variable {A Y : Type} {n b l : ℕ}

/-- One loop iteration per vertex, followed by the corresponding
round of draws. The initialized array is overwritten at all positions. -/
def send (request : Vertex n → (Y → Trace A) → Trace A)
    (finish : (Vertex n → Y) → Trace A) :
    List (Vertex n) → (Vertex n → Y) → Trace A
  | [],a => finish a
  | v::vs,a => .tick .row (request v (fun y => send request finish vs (Function.update a v y)))

theorem send_eq (request : Vertex n → (Y → Trace A) → Trace A)
    (ask : Vertex n → (Y → Random.Code A) → Random.Code A)
    (same : ∀ v g, (request v g).erase = ask v (fun y => (g y).erase))
    (finish : (Vertex n → Y) → Trace A) (xs : List (Vertex n)) (a : Vertex n → Y) :
    (send request finish xs a).erase =
      issue ask (fun z => (finish z).erase) xs a := by
  induction xs generalizing a with
  | nil => rfl
  | cons v vs ih => simp only [send,erase,issue,same,ih]

theorem send_time (request : Vertex n → (Y → Trace A) → Trace A) (c : ℕ)
    (cap : ∀ v (g : Y → Trace A) t, (∀ y, (g y).fits t) → (request v g).fits (t+c))
    (finish : (Vertex n → Y) → Trace A) (h : ∀ z, (finish z).fits b)
    (xs : List (Vertex n)) (a : Vertex n → Y) :
    (send request finish xs a).fits (b+xs.length*(c+6)) := by
  induction xs generalizing a with
  | nil => simpa [send] using h a
  | cons v vs ih =>
    rw [send,List.length_cons,Nat.succ_mul,← Nat.add_assoc,← Nat.add_assoc]
    apply charge .row
    exact cap _ _ _ (fun y => ih (Function.update a v y))

def batches (I : Input n) (k : ℕ) (f : OrderTape n → Trace A) :=
  send (fun v => pull (I.degree v) k) f (List.finRange n) (fun _ => [])

theorem batches_eq (I : Input n) (k : ℕ) (f : OrderTape n → Trace A) :
    (batches I k f).erase = rows I k (fun z => (f z).erase) :=
  send_eq (fun v => pull (I.degree v) k) (fun v => dice (I.degree v) k) (fun v g => pull_eq (I.degree v) k g) f _ _

theorem batches_time (I : Input n) (k : ℕ) (f : OrderTape n → Trace A)
    (h : ∀ z, (f z).fits b) :
    (batches I k f).fits (b+n*(2+12*min k n+6)) := by
  have e := send_time (fun v => pull (I.degree v) k) (2+12*min k n) (fun v g t a => by
    have le : I.degree v ≤ n := by
      rw [← Scan.degree_match]
      change (nb I.graph v).card ≤ n
      simpa [Vertex] using Finset.card_le_univ (nb I.graph v)
    exact more (pull_time _ _ g a) (by rw [← Nat.add_assoc];gcongr)) f h
    (List.finRange n) (fun _ => [])
  rwa [List.length_finRange] at e

def colors (n : ℕ) (lp : 0 < l) (f : (Vertex n → ℕ) → Trace A) :=
  send (fun _ => Trace.ask l lp) f (List.finRange n) (fun _ => 0)

theorem colors_eq (n : ℕ) (lp : 0 < l) (f : (Vertex n → ℕ) → Trace A) :
    (colors n lp f).erase = color n lp (fun z => (f z).erase) :=
  send_eq (fun _ => Trace.ask l lp) (fun _ => Program.ask l lp)
    (fun _ _ => rfl) f _ _

theorem colors_time (n : ℕ) (lp : 0 < l) (f : (Vertex n → ℕ) → Trace A)
    (h : ∀ z, (f z).fits b) : (colors n lp f).fits (b+n*6) := by
  have e := send_time (fun _ => Trace.ask l lp) 0 (fun _ _ _ a => a) f h
    (List.finRange n) (fun _ => 0)
  rwa [List.length_finRange] at e

def prepare (I : Input n) (lp : 0 < l) (k : ℕ) : Trace (Data n) :=
  .tick .setup (batches I (prefixCount I l) fun a =>
    colors n lp fun z => batches I k (fun t => .stop (some (a,z,t))))

theorem prepare_eq (I : Input n) (lp : 0 < l) (k : ℕ) :
    (prepare I lp k).erase = draw I lp k := by
  simp only [prepare,draw,erase,batches_eq,colors_eq]

theorem prepare_time (I : Input n) (lp : 0 < l) (k : ℕ) :
    (prepare I lp k).fits (16*depth I l k+24*n+4) := by
  unfold prepare
  apply charge .setup
  apply more (batches_time I _ _ (fun a =>
    colors_time n lp _ (fun z => batches_time (b := 0) I k (fun t => Trace.stop (some (a,z,t))) (fun _ => trivial))))
  unfold depth
  nlinarith [Nat.zero_le (n*min k n), Nat.zero_le (n*min (prefixCount I l) n)]

theorem rank_trace (I : Input n) (lp : 0 < l) (r j : ℕ) (x : SeedAt I l r j) :
    let t := (prepare I lp (2*r*j)).play x
    t.val = (readRanks I lp r j x).val ∧
    t.steps ≤ (readRanks I lp r j x).steps+16*depth I l (2*r*j)+24*n+4 := by
  have h := play_refines _ x (prepare_time I lp (2*r*j))
  rw [prepare_eq] at h
  exact ⟨h.1,by simpa only [readRanks,add_assoc] using h.2⟩

end Spanning.Stage.Word.Trace
