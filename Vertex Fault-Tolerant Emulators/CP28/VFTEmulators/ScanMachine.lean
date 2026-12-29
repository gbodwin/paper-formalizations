import VFTEmulators.PairBits
namespace VFTEmulators.Fast
open Finset
variable {n t m : ℕ}

/-- Boolean query tree on an adjacency matrix and bits. The threshold
instruction scans its children by a loop. No unit-cost threshold oracle. -/
inductive Query (n t : ℕ) where
  | lit (a : Bool)
  | edge (x y : Fin n)
  | test (i : Fin t) (side : Bool) (j : Fin (width n)) (v : Bool)
  | both (a b : Query n t)
  | either (a b : Query n t)
  | neg (a : Query n t)
  | threshold (m d : ℕ) (children : Fin m → Query n t)

abbrev Matrix (n : ℕ) := Fin n → Fin n → Bool

/-- Run all children, including both sides of Boolean connectives.
The pair stores (answer, charged instructions). In a scan, charge
two setup operations, three per iteration (test, add, advance) and
two final operations (test, compare). -/
def scan {α : Type} (g : α → Bool × ℕ) : List α → ℕ × ℕ
  | [] => (0,2)
  | x::xs =>
    let a := g x
    let b := scan g xs
    (a.1.toNat+b.1,a.2+3+b.2)

def run (A : Matrix n) (w : Coins n t) : Query n t → Bool × ℕ
  | .lit a => (a,1)
  | .edge x y => (A x y,1)
  | .test i s j v => (((if s then (w i).2 else (w i).1) j == v),2)
  | .both a b =>
    let x := run A w a
    let y := run A w b
    (x.1 && y.1,x.2+y.2+1)
  | .either a b =>
    let x := run A w a
    let y := run A w b
    (x.1 || y.1,x.2+y.2+1)
  | .neg a =>
    let x := run A w a
    (!x.1,x.2+1)
  | .threshold u d g =>
    let z := scan (fun i => run A w (g i)) (List.finRange u)
    (decide (z.1 < d),z.2+2)

theorem scan_fst {α : Type} (g : α → Bool × ℕ) (l : List α) :
    (scan g l).1 = l.countP (fun i => (g i).1) := by
  induction l with
  | nil => simp [scan]
  | cons a l ih => cases eq : (g a).1 <;> simp [scan,ih,eq,Nat.add_comm]

theorem scan_work {α : Type} (g : α → Bool × ℕ) (l : List α) {u : ℕ}
    (h : ∀ i, (g i).2 ≤ u) : (scan g l).2 ≤ l.length*(u+3)+2 := by
  induction l with
  | nil => simp [scan]
  | cons a l ih =>
    simp only [scan,List.length_cons,add_mul,one_mul]
    have := h a
    omega

variable (A : Matrix n) (w : Coins n t)

theorem below_spec (g : Fin m → Query n t) (d : ℕ) :
    (run A w (.threshold m d g)).1 = true ↔
      (univ.filter fun i => (run A w (g i)).1 = true).card < d := by
  simp only [run,decide_eq_true_eq,scan_fst,List.countP_eq_length_filter]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _),
    List.toFinset_filter,List.toFinset_finRange]

theorem below_work (g : Fin m → Query n t) (d u : ℕ)
    (h : ∀ i, (run A w (g i)).2 ≤ u) :
    (run A w (.threshold m d g)).2 ≤ m*(u+3)+4 := by
  have b := scan_work (fun i => run A w (g i)) (List.finRange m) h
  simp only [run]
  rw [List.length_finRange] at b
  omega

def anyQ (g : Fin m → Query n t) : Query n t := .neg (.threshold m 1 g)

theorem any_spec (g : Fin m → Query n t) :
    (run A w (anyQ g)).1 = true ↔ ∃ i, (run A w (g i)).1 = true := by
  have h := not_congr (below_spec A w g 1)
  simpa [anyQ,run,Nat.one_le_iff_ne_zero,Finset.Nonempty,← card_pos] using h

theorem any_work (g : Fin m → Query n t) (u : ℕ)
    (h : ∀ i, (run A w (g i)).2 ≤ u) :
    (run A w (anyQ g)).2 ≤ m*(u+3)+5 :=
  Nat.add_le_add_right (below_work A w g 1 u h) 1
end VFTEmulators.Fast
