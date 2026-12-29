import Spanning.SingleDraw

namespace Spanning.Memory.Single
open Sampling Sampling.Machine Random Bounds CPU
variable {n L b j w d : ℕ} {I : Input n} {M : Machine n} {a : Live (Vertex n)}

def returnEdge (e : Edge n) (_ : ℕ) : Meter n (Edge n) := .halt (some e)

def reference (a : Live (Vertex n)) (d : Vertex n → ℕ) (b L t : ℕ) :=
  Meter.bin (Memory.view a) L (Meter.atBin d (Memory.view a) b L returnEdge t)

def charged (a : Live (Vertex n)) (d : Vertex n → ℕ) (b L t : ℕ) :=
  chooseRow a L (untilDraw a d b L returnEdge t)

theorem paid (a : Live (Vertex n)) (d : Vertex n → ℕ) (b L t : ℕ) :
    Pays (rate L) (charged a d b L t) (reference a d b L t) (16*L+16) :=
  pay_row a (fun _ => pay_draw a d b (fun e _ => .finish (some e) _) t _)

theorem evaluate (m : Models a M.store) (I : Input n) (b L j : ℕ) :
    Port.eval I (Meter.erase (reference a I.degree b L (budget j))) = source I M b L j := by
  simp only [reference,Meter.erase_bin,Meter.erase_at,same_bin m,same_at m]
  simp only [Port.bin,Port.toss_eq,Port.atBin_eq,source,Random.draw,newBin]
  rfl

theorem outcome (m : Models a M.store) (I : Input n) (b L j : ℕ)
    (x : Coins j L) :
    (CPU.timed I (charged a I.degree b L (budget j)) 0 x).1 = fixed x (source I M b L j) := by
  rw [(timed_spec _ _ 0 0 0 le_rfl _).1,Meter.output,Port.tree_eq,
    (paid _ _ _ _ _).same_port,evaluate m]

end Spanning.Memory.Single
