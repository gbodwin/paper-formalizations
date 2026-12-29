import Spanning.StageClear

namespace Spanning.Stage
open Scan Multi Color Random Shuffle Finset
variable {n l r j : ℕ} {I : Input n}

def prefixCount (I : Input n) (l : ℕ) : ℕ :=
  if volume I.graph ≤ n*l^2 then 0 else l

def draw (I : Input n) (lp : 0 < l) (k : ℕ) : Code (Data n) :=
  rows I (prefixCount I l) fun a =>
    color n lp fun z => rows I k (fun t => .stop (some (a,z,t)))

def depth (I : Input n) (l k : ℕ) :=
  n*min k n+n+n*min (prefixCount I l) n

theorem draw_ok (I : Input n) (lp : 0 < l) (le : l ≤ n) (k : ℕ) :
    Program.budget (Nat.clog 2 n) (draw I lp k) (depth I l k) := by
  have h := Nat.le_pow_clog (by decide : 1 < 2) n
  apply rows_budget I _ h
  intro a
  apply color_budget lp (le.trans h)
  intro z
  rw [← zero_add (n*min k n)]
  exact rows_budget I k h _ (fun _ => trivial)

def clip (I : Input n) (l k : ℕ) (p : Data n) : Data n :=
  ((fun v => (p.1 v).take (prefixCount I l)), truncate k p.2)

theorem draw_law (I : Input n) (lp : 0 < l) (k : ℕ) (loss : Option (Data n) → ℚ) :
    Program.ideal loss (draw I lp k) =
      expectation (domain I l) (fun p => loss (some (clip I l k p))) := by
  rw [draw,rows_ideal]
  simp only [color_law,rows_ideal,Program.ideal,expectation,domain,Prepare.domain,
    sum_product,card_product,Nat.cast_mul,Sampling.sum_rat_div,div_div,clip,truncate]
  ring

end Spanning.Stage
