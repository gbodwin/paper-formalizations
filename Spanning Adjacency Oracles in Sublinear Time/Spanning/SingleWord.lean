import Spanning.SingleBare

namespace Spanning.Memory.Single
open Sampling Sampling.Machine Random Bounds CPU Register
variable {n L R b f : ℕ} {I : Input n} {M : Machine n} {a : Live (Vertex n)}
  {H : RAM.Heap} {B : Banks n L}

def physical (B : Banks n L) (a : Live (Vertex n)) (d : Vertex n → ℕ) (b t : ℕ) :=
  selectRow B (drawB B a d b returnEdge t)

theorem physical_twin (h : Limits n L R) (s : Safe a H b L f) (stage : b < L)
    (m : Register.Represents a.index B) (I : Input n) (t : ℕ) :
    Twin (physical B a I.degree b t) (charged a I.degree b L t) := by
  apply select_row (space h) m s.live.rows
  intro i hi
  exact same_drawB (p := returnEdge) (q := returnEdge) h s stage m I (fun e _ => .halt (some e)) t i hi

theorem charged_legal (h : Limits n L R) (s : Safe a H b L f) (I : Input n) (t : ℕ) :
    Legal I L (charged a I.degree b L t) := by
  apply legal_row (space h) s
  intro i hi
  exact legal_draw (p := returnEdge) h s (fun _ _ => trivial) t i hi

def run (B : Banks n L) (a : Live (Vertex n)) (I : Input n) (b j : ℕ) (x : Coins j L) :=
  direct L I (physical B a I.degree b (budget j)) 0 x

theorem run_eq (h : Limits n L R) (s : Safe a H b L f) (stage : b < L)
    (m : Register.Represents a.index B) (I : Input n) (j : ℕ) (x : Coins j L) :
    run B a I b j x = CPU.timed I (charged a I.degree b L (budget j)) 0 x :=
  (physical_twin h s stage m I _).refines (space h) I 0 x le_rfl (charged_legal h s I _)

def work (L j : ℕ) := rate L * (1+depth j) + (depth j*price j (L+L)+1)

theorem run_work (h : Limits n L R) (s : Safe a H b L f) (stage : b < L)
    (m : Register.Represents a.index B) (I : Input n) (j : ℕ) (x : Coins j L) :
    (run B a I b j x).2 ≤ work L j := by
  have le : 0+(16*L+16) ≤ rate L*1 := by unfold rate reserve;omega
  have p := (paid a I.degree b L (budget j)).run_le I 0 1 le x
  have q := bare_run (bare_reference a I.degree b L (budget j)) I 1 x
  rw [run_eq h s stage m]
  apply (timed_spec _ _ 0 0 0 le_rfl _).2.trans
  rw [zero_add]
  exact Nat.add_le_add_right (p.trans (Nat.mul_le_mul_left _ q)) _

end Spanning.Memory.Single
