import Spanning.FiniteBankUpper

namespace Spanning.Memory.Single
open Sampling Sampling.Machine Random Finset
variable {n L b : ℕ} {I : Input n} {M : Machine n} {s : State (Vertex n)}

def budget (j : ℕ) := 8*(1+j)
def depth (j : ℕ) := 5*budget j+1
abbrev Coins (j L : ℕ) := Seed j (L+L) (depth j)
def source (I : Input n) (M : Machine n) (b L j : ℕ) :=
  Random.draw I M b L (fun e _ => .stop (some e)) (budget j)

theorem source_budget (v : Machine.Valid M I s b) (large : n ≤ 2^L) (j : ℕ) :
    Program.budget (L+L) (source I M b L j) (depth j) :=
  draw_budget (next := fun e _ => .stop (some e)) v large (fun _ _ _ => trivial) (budget j)

theorem source_law (v : Machine.Valid M I s b) (large : n ≤ 2^L)
    (live : (State.pool I.graph s b).Nonempty) (j : ℕ)
    (g : Option (Edge n) → ℚ) (nn : ∀ x, 0 ≤ g x) (bad : g none = 1) :
    let E := State.pool I.graph s b
    average (fun a : Coins j L => g (fixed a (source I M b L j))) ≤
      (∑ e ∈ E, g (some e)) / E.card + ((depth j : ℚ)+1)/2^j := by
  intro E
  let a := actual v.data.group large live
  have t := source_budget v large j
  rw [fixed_law j g bad t]
  apply (Program.compare nn j t).trans
  rw [source,one_law v large live g bad _ (fun e _ => g (some e)) (fun _ _ _ => rfl)]
  have le := a.deadline (d := 0) (next := fun e _ => g (some e))
    (f := fun e => g (some e)) (fun _ _ => nn _) (fun e _ k =>
      le_add_of_nonneg_right (by unfold Lottery.err; positivity)) (budget j)
  have ep : Lottery.err 1 (budget j) ≤ 1/(2:ℚ)^j :=
    (le_div_iff₀ (by positivity : (0:ℚ) < 2^j)).mpr (Lottery.err_cap 1 j)
  have q := le.trans (add_le_add le_rfl ep)
  apply (add_le_add q (le_refl ((depth j : ℚ)/2^j))).trans
  change (∑ e ∈ E, g (some e)) / E.card + 1/(2:ℚ)^j + _ ≤ _
  exact le_of_eq (by ring)

end Spanning.Memory.Single
