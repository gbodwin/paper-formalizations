import Spanning.Primitive

namespace Spanning.Random
open Finset
variable {A : Type}

/-- A branch with exactly 2^k equally likely outcomes consumes k bits.
The compiler below actually uses a rectangular block of Boolean choices. -/
def BitCost : Dice A → ℕ → Prop
| .done _, _ => True
| .roll E _ child, d => ∃ k v, E.card = 2^k ∧ k+v ≤ d ∧ ∀ w ∈ E, BitCost (child w) v

def boolean (j : ℕ) : Code A → Dice (Option A)
| .stop x => .done x
| .ask m _ next =>
  let b := Nat.clog 2 m
  .roll (univ : Finset (Fin j → Block b)) univ_nonempty fun w =>
    match select m w with
    | none => .done none
    | some a => boolean j (next (number b a))

theorem bit_law (j : ℕ) (P : Option A → Prop) [DecidablePred P] (timeout : P none)
    (p : Code A) :
    Dice.prob P (boolean j p) = Program.compiled (fun a => if P a then 1 else 0) j p := by
  induction p with
  | stop x => rfl
  | ask m pos next ih =>
    rw [boolean,Dice.prob,Program.compiled,fairMean]
    simp only [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    congr 1
    apply sum_congr rfl
    intro w _
    unfold score
    cases h : select m w with
    | none => simp [Dice.prob,timeout]
    | some a => exact ih _

theorem bit_cost (j : ℕ) {p : Code A} {width d : ℕ} (h : Program.budget width p d) :
    BitCost (boolean j p) (d*(width*j)) := by
  induction p generalizing d with
  | stop x => trivial
  | ask m pos next ih =>
    cases d with
    | zero => exact False.elim h
    | succ d =>
      rw [Program.budget] at h
      let b := Nat.clog 2 m
      have le : b ≤ width := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr h.1
      rw [boolean,BitCost]
      refine ⟨b*j,d*(width*j),?_,?_,?_⟩
      · simp [Block,b,pow_mul]
      · rw [Nat.succ_mul,Nat.add_comm (b*j)]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _
      · intro w _
        split
        · trivial
        · rename_i a eq
          exact ih _ (h.2 _ (mem_filter.mp (select_some eq)).2)

end Spanning.Random
