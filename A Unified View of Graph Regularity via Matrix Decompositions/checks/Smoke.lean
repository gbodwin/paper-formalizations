import PartRise
set_option synthInstance.maxSize 4096
open GraphRegularity GraphRegularity.Gate GraphRegularity.Machine GraphRegularity.Gate.Addr
open GraphRegularity.Gate.Trial GraphRegularity.Gate.LearnRun
def drive {α : Type} (f : α → Option α) : ℕ → α → α
  | 0,x => x
  | k+1,x => match f x with
    | none => x
    | some y => drive f k y
def check {A B : Type} [DecidableEq B] (p : Box A B) (x : A) (y : B) : Bool :=
  let s := drive p.step 14000000 (p.start x)
  (p.step s).isNone && decide (p.out s = some y)
namespace Tests
open GraphRegularity.Gate.Trial.Partition
def sampleGraph (i j : Fin 4) := decide (i.val < 2 ∧ j.val < 2)
def no (n : ℕ) (_ _ : Fin n) := false
def identity (i j : Fin 3) := decide (i=j)
def probe (x : ℕ) := check Linear.read (Compact.pack [(x:ℚ),0,2,9])
    (x+11,Compact.pack [0,1,(x:ℚ),0,2,9])
def countTest (e : ℚ) :=
  check Count.parse (3,(Gate.bits 12 (Occ.count e)).reverse) (Count.limit 3 e)
def tryGraph {n : ℕ} (g : Fin n → Fin n → Bool) :=
  check Looped.route (Looped.data 4 2 (1/3) g) (Looped.output 4 2 (1/3) g) &&
  check Looped.pad (Looped.feed g)
    (n,Pool.input (Key.vs n) (TableRun.padList (graphQ g) (Key.vs n)),Key.Finish.graph g)
def trial (i j : Bool) :=
  check (Looped.fallback i j) (Looped.feed identity)
    (Handoff.answer i identity (Looped.result identity i j))
#eval ((List.range 41).all probe, ([1,1/2,1/3,1/7,2,0]:List ℚ).all countTest,
  tryGraph (no 0),tryGraph (no 4),tryGraph identity,tryGraph sampleGraph,
  [true,false].all fun i => [true,false].all fun j => trial i j)
end Tests
