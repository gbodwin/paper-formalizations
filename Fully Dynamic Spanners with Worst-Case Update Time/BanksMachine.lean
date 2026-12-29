import BanksCost
namespace DynamicSpanners.Regroup.Link.Cycle
open Buffered Finset
variable {n : ℕ}
abbrev Samples (n : ℕ) := List (List (Fin n))
abbrev Side (n : ℕ) := System (Fin n)

def move (c : Settings) (a b : Side n) (e : Arc n) : Side n × Side n × ℕ :=
  if e ∈ a.master.1.graph then
    let t := action c a e
    match migrant t.master.1.graph with
    | none => (t,b,2+work c a e)
    | some f => (action c t f,action c b f,2+work c a e+work c t f+work c b f)
  else match migrant a.master.1.graph with
    | none => (a,action c b e,2+work c b e)
    | some f =>
      let u := action c b e
      (action c a f,action c u f,2+work c b e+work c a f+work c u f)

theorem move_ok {c : Settings} (hp : 0<c.K) (us : Samples n) (s t : Log (Fin n)) (e : Arc n) :
    let v := direct s t e
    let q := move c (bank c us s) (bank c us t) e
    q.1 = bank c us v.1 ∧ q.2.1 = bank c us v.2 ∧ q.2.2 ≤ 2+3*budget c us.length := by
  have atBank (p : Log (Fin n)) := (bank_ok hp us p).2.2.2
  have a := atBank s e
  have b := atBank t e
  dsimp only [move,direct]
  rw [(bank_ok hp us s).1]
  split
  · rw [push_eq,(bank_ok hp us (Buffered.push s e)).1]
    cases h : migrant (Buffered.push s e).now with
    | none => exact ⟨rfl,rfl,by dsimp;omega⟩
    | some f =>
      have d := atBank (Buffered.push s e) f
      have k := atBank t f
      exact ⟨push_eq ..,push_eq ..,by dsimp;omega⟩
  · cases h : migrant s.now with
    | none => exact ⟨rfl,push_eq ..,by dsimp;omega⟩
    | some f =>
      have d := atBank s f
      have k := atBank (Buffered.push t e) f
      dsimp only
      rw [push_eq c us t e]
      exact ⟨push_eq ..,push_eq ..,by omega⟩

structure Machine (n : ℕ) where
  base : Side n
  left : Side n
  right : Side n
  age : ℕ

def bootPair (c : Settings) (us : Samples n) : Machine n :=
  let v := create c.K c.d c.x us
  ⟨v,v,v,0⟩

def turn (c : Settings) (m : Machine n) (e : Arc n) : Machine n × ℕ :=
  let z := move c m.left m.right e
  let next := if m.age+1 = n^2 then
      Machine.mk m.base z.2.1 m.base 0
    else Machine.mk m.base z.1 z.2.1 (m.age+1)
  (next,1+z.2.2)

def realize (c : Settings) (us : Samples n) (s : Pair (Fin n)) : Machine n :=
  ⟨create c.K c.d c.x us,bank c us s.old,bank c us s.new,s.age⟩

theorem turn_ok {c : Settings} (hp : 0<c.K) (us : Samples n) (v : Fin n)
    (s : Pair (Fin n)) (e : Arc n) :
    let q := turn c (realize c us s) e
    q.1 = realize c us (step v s e) ∧ q.2 ≤ 3+3*budget c us.length := by
  obtain ⟨a,b,h⟩ := move_ok hp us s.old s.new e
  dsimp only [turn,realize,step]
  rw [a,b]
  split <;> exact ⟨rfl,by omega⟩

def machine (c : Settings) (us : Samples n) (E : ℕ → Arc n) : ℕ → Machine n
  | 0 => bootPair c us
  | i+1 => (turn c (machine c us E i) (E i)).1

theorem machine_eq {c : Settings} (hp : 0<c.K) (us : Samples n) (v : Fin n)
    (E : ℕ → Arc n) (i : ℕ) : machine c us E i = realize c us (logs v E i) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [machine,ih,logs];exact (turn_ok hp us v _ _).1
end DynamicSpanners.Regroup.Link.Cycle
