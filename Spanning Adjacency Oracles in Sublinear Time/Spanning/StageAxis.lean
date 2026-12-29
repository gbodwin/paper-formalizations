import Spanning.StageUnion
import Spanning.StageRun
import Spanning.GeneralCode

namespace Spanning.Stage
open Finset Multi Color Scan
variable {n l r j : ℕ} {I : Input n} {m : Mode} {hn : 2 ≤ n}

abbrev Indices (I : Input n) (m : Mode) := Axis I.graph (base m n)
abbrev levelAt (I : Input n) (m : Mode) := ellAt I.graph (base m n)
abbrev cutoff (I : Input n) (hn : 2 ≤ n) (m : Mode) := delta I.graph hn (base m n)
abbrev rounds (n : ℕ) := 100*Nat.clog 2 n
abbrev Seeds (I : Input n) (m : Mode) (r : ℕ) :=
  ∀ i : Indices I m, SeedAt I (levelAt I m i) r (rounds n)

theorem scale_pos (hn : 2 ≤ n) (i : Indices I m) : 0 < levelAt I m i :=
  positive (base_spec m hn).1 i

theorem rounds_pos (hn : 2 ≤ n) : 0 < rounds n :=
  Nat.mul_pos (by decide) (Nat.clog_pos (by decide) hn)

def Success (I : Input n) (hn : 2 ≤ n) (m : Mode) (r : ℕ) (s : Seeds I m r) :=
  ∀ i : Indices I m, Obtained I m (scale_pos hn i) r (rounds n) (s i)

end Spanning.Stage
