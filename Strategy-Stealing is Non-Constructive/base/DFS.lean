import Init
/-! Deterministic depth-first minimax. The stack holds just a parent position,
    a pending move and a suffix of untried moves. The branch test can request
    either value and can flip a child's answer for normal play. -/
namespace Steal.DFS
variable {S X : Type}
structure Rules (S X : Type) where
  stop : S → Option Bool
  moves : S → List X
  child : S → X → S
  want : S → Bool
  flip : Bool
  size : S → Nat

def matchesChild (g : Rules S X) (s : S) (v : Bool) := (v != g.flip) == g.want s

abbrev Answer (X : Type) := Bool × Option X
def scan (g : Rules S X) (s : S) (f : X → Answer X) : List X → Answer X
| [] => (!g.want s,none)
| x :: tail =>
  if matchesChild g s (f x).1 then (g.want s,some x) else scan g s f tail

def solve (g : Rules S X) : Nat → S → Answer X
| 0, s => ((g.stop s).getD (!g.want s),none)
| d+1, s =>
  match g.stop s with
  | some b => (b,none)
  | none => scan g s (fun x => solve g d (g.child s x)) (g.moves s)

inductive Cmd (S X : Type)
| visit (s : S)
| seek (s : S) (xs : List X)
| ret (ans : Answer X)
abbrev Frame (S X : Type) := S × X × List X
abbrev Stack (S X : Type) := List (Frame S X)
abbrev Config (S X : Type) := Cmd S X × Stack S X
open Cmd

def step (g : Rules S X) : Config S X → Config S X
| (visit s,k) =>
  match g.stop s with
  | some b => (ret (b,none),k)
  | none => (seek s (g.moves s),k)
| (seek s [],k) => (ret (!g.want s,none),k)
| (seek s (x :: xs),k) => (visit (g.child s x),(s,x,xs) :: k)
| (ret a,[]) => (ret a,[])
| (ret a,(s,x,xs) :: k) =>
  if matchesChild g s a.1 then (ret (g.want s,some x),k) else (seek s xs,k)

def frame (g : Rules S X) (f : Frame S X) := g.size f.1 + f.2.2.length + 2
def space (g : Rules S X) (c : Config S X) :=
  (c.2.map (frame g)).sum + match c.1 with
  | visit s => g.size s + 1
  | seek s xs => g.size s + xs.length + 2
  | ret _ => 3

inductive Path (g : Rules S X) (cap : Nat) : Config S X → Config S X → Prop
| refl {a : Config S X} : space g a ≤ cap → Path g cap a a
| next {a c : Config S X} : space g a ≤ cap → Path g cap (step g a) c → Path g cap a c

variable {g : Rules S X} {a b c : Config S X} {cap : Nat}
theorem Path.join (p : Path g cap a b) (q : Path g cap b c) : Path g cap a c := by
  induction p with
  | refl => exact q
  | next h _ ih => exact .next h (ih q)

/-- An invariant which applies to all reachable children. -/
def Bounded (g : Rules S X) (L : Nat) : Nat → S → Prop
| 0,s => g.size s + (g.moves s).length + 3 ≤ L ∧
    (g.stop s = none → g.moves s = [])
| d+1,s => g.size s + (g.moves s).length + 3 ≤ L ∧
    (g.stop s = none → ∀ x, x ∈ g.moves s → Bounded g L d (g.child s x))

theorem execute (g : Rules S X) (L d : Nat) (s : S) (h : Bounded g L d s)
    (k : Stack S X) (cap : Nat)
    (room : (k.map (frame g)).sum + (d+1)*L ≤ cap) :
    Path g cap (visit s,k) (ret (solve g d s),k) := by
  induction d generalizing s k with
  | zero =>
    rw [Bounded] at h
    simp only [Nat.zero_add,Nat.one_mul] at room
    apply Path.next
    · simp only [space]; omega
    cases e : g.stop s with
    | some v =>
      simp only [step,solve,e,Option.getD_some]
      apply Path.refl; simp only [space]; omega
    | none =>
      have empty := h.2 e
      simp only [step,solve,e,empty,Option.getD_none]
      apply Path.next
      · simp only [space,List.length_nil]; omega
      apply Path.refl; simp only [step,space]; omega
  | succ d ih =>
    rw [Bounded] at h
    rw [Nat.succ_mul] at room
    have base : L ≤ (d+1)*L := by rw [Nat.succ_mul]; omega
    apply Path.next
    · simp only [space]; omega
    cases e : g.stop s with
    | some v =>
      simp only [step,solve,e]
      apply Path.refl; simp only [space]; omega
    | none =>
      simp only [step,solve,e]
      suffices ∀ xs, (∀ x, x ∈ xs → x ∈ g.moves s) → xs.length ≤ (g.moves s).length →
          Path g cap (seek s xs,k)
            (ret (scan g s (fun x => solve g d (g.child s x)) xs),k) from
        this _ (fun _ m => m) (Nat.le_refl _)
      intro xs
      induction xs with
      | nil =>
        intro _ _
        apply Path.next
        · simp only [space,List.length_nil]; omega
        apply Path.refl; simp only [step,space]; omega
      | cons x xs more =>
        intro sub le
        rw [List.length_cons] at le
        apply Path.next
        · simp only [space,List.length_cons]; omega
        rw [step]
        apply Path.join (ih _ (h.2 e x (sub x (by simp))) _ ?_)
        · apply Path.next
          · simp only [space,List.map_cons,List.sum_cons,frame]; omega
          rw [step,scan]
          split
          · apply Path.refl; simp only [space]; omega
          · exact more (fun i m => sub i (by simp [m])) (by omega)
        · simp only [List.map_cons,List.sum_cons,frame]; omega

theorem root (g : Rules S X) (L d : Nat) (s : S) (h : Bounded g L d s) :
    Path g ((d+1)*L) (visit s,[]) (ret (solve g d s),[]) :=
  execute _ _ _ _ h _ _ (by simp)

theorem scan_iff (g : Rules S X) (s : S) (f : X → Answer X) (xs : List X) :
    ((scan g s f xs).1 = g.want s ↔ ∃ i, i ∈ xs ∧ matchesChild g s (f i).1 = true) ∧
    (∀ i, (scan g s f xs).2 = some i → i ∈ xs ∧ matchesChild g s (f i).1 = true) ∧
    ((scan g s f xs).1 = g.want s → ∃ i, (scan g s f xs).2 = some i) := by
  induction xs with
  | nil => simp [scan]
  | cons i xs ih =>
    rw [scan]
    split
    · simp; grind
    · simp; grind
end Steal.DFS
