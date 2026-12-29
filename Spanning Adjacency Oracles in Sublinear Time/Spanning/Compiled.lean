import Spanning.Encoding
import Spanning.Epsilon

/-! Single-oracle output using sparse trie lookup and the two input models.
The random experiment here is still the ideal uniform sampling process. -/
namespace Spanning
open State DecoderState
variable {n : ℕ}
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]

def correct (I : Input n) (ε : K) (z : RunState (Vertex n)) : Prop :=
  let H := output I.graph z.cur
  let d := encode z.cur
  Spans I.graph H ∧ (H.card : K) ≤ (1+ε)*n ∧
    (DecoderState.replay n z.cur.saved.toList).2 ≤ (n-1)*(height n+1) ∧
    (∀ x y, ((d.ordinary I x y).1 = true ↔ key x y ∈ H) ∧
      (d.ordinary I x y).2 = height n+4) ∧
    (∀ x y, key x y ∈ I.graph →
      ((d.promised x y).1 = true ↔ key x y ∈ H) ∧ (d.promised x y).2 = height n+3)

open Classical in
theorem ideal_decoder (I : Input n) (hn : 2 ≤ n) {ε : K} (ep : 0 < ε) (es : ε < 1) :
    let L := Nat.clog 2 n
    Dice.prob (fun z => ¬correct I ε z)
      (process I.graph L (factor ε L) (L*99) (n+L) initial) * ((n^97 : ℕ) : ℚ) ≤ 1 := by
  intro L
  have card : Fintype.card (Vertex n) = n := Fintype.card_fin _
  have large : n ≤ 2^L := Nat.le_pow_clog (by decide) _
  have lp : 0 < L := Nat.clog_pos (by decide) hn
  have hl : L ≤ n := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    (Nat.lt_two_pow_self).le
  have p := rounded ep es lp (V := Vertex n) (by rw [card]; exact large)
  let P := fun z => ¬correct I ε z
  let D := process I.graph L (factor ε L) (L*99) (n+L) initial
  have bound : Dice.prob P D * ((2^(L*99) : ℕ) : ℚ) ≤ ((n+L : ℕ) : ℚ) := by
    have init := valid_initial I.graph L (allowance ε (Fintype.card (Vertex n)) L)
    rw [show Fintype.card (Vertex n)+L = n+L by rw [card]] at init
    apply adaptive p (L*99) _ _ init
    intro u v eq no
    apply no
    refine ⟨lemma_2_4 v.built,?_,encoding_cost v.built,ordinary_ok _ I,promised_ok _ I⟩
    have past := v.past
    rw [eq] at past
    have c := size_at_exits v.built p.large u.2.exit (fun i hi => (past i hi).1)
      (fun i hi => (past i hi).2)
    rw [card] at c
    apply le_trans (Nat.cast_le.mpr c)
    rw [Nat.cast_add,add_mul,one_mul]
    exact add_le_add (Nat.cast_le.mpr (Nat.sub_le n 1)) (total_extra ep lp n)
  have a : (0 : ℚ) < ((n+L : ℕ) : ℚ) := by exact_mod_cast (show 0 < n+L by omega)
  have b : ((n+L : ℕ) : ℚ) * ((n^97 : ℕ) : ℚ) ≤ ((2^(L*99) : ℕ) : ℚ) := by
    exact_mod_cast dyadic_budget hn hl large
  apply le_of_mul_le_mul_right _ a
  rw [one_mul,mul_assoc,mul_comm _ ((n+L : ℕ) : ℚ)]
  exact (mul_le_mul_of_nonneg_left b (Dice.prob_unit P D).1).trans bound

end Spanning
