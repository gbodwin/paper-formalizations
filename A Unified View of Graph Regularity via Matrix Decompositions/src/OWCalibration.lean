import OWTolerance
namespace GraphRegularity.Occ.Word
open GraphRegularity.Machine GraphRegularity.Machine.WL GraphRegularity.Cost

variable {b : ℕ} {ε : ℚ}

def countExpr (ε : ℚ) : Expr := .binary .div (.lit 1) (.binary .mul (.lit ε) (.lit ε))
def countPrice (b : ℕ) := WL.rounding b 2

theorem countEq (ε : ℚ) : ⌊(countExpr ε).value⌋₊ = Occ.count ε := by
  simp only [countExpr,Expr.value,eval,Occ.count,pow_two]

theorem countValid (he : Bits b (ε:ℝ)) : WL.Valid b 2 (countExpr ε) :=
  ⟨⟨oneBit,he,he⟩,le_rfl⟩

def countBill (he : Bits b (ε:ℝ)) : Bill (Occ.count ε) (countPrice b) := by
  let t := Expr.amount (WL.w b 2) (countExpr ε)
  have h := Expr.amount_ok (countValid he).1 (w:=Expr.width 2 b) le_rfl
  exact ⟨t.1.1,t.2,(congrArg Prod.fst h.1).trans (countEq ε),h.2⟩

theorem floor_lt {x : ℚ} {k : ℕ} (h : Machine.Fits k (rep x)) :
    ⌊x⌋₊ < 2^k := by
  have t := congrArg Prod.fst (round_spec h).1
  change (Machine.rounds k (rep x)).1.1 = ⌊x⌋₊ at t
  rw [← t]
  unfold Machine.rounds rep
  dsimp only
  split
  · exact pow_pos (by decide) _
  · rw [(split_spec (show x.num.natAbs < 2^k from h.1) x.den_pos).1]
    exact (Nat.div_le_self _ _).trans_lt h.1

theorem countFits (he : Bits b (ε:ℝ)) : (countBill he).out < 2^(WL.w b 2) := by
  rw [(countBill he).exactOut,← countEq]
  exact floor_lt (fits_bits (Expr.valBits (countValid he).1))

def depthPrice (b : ℕ) := countPrice b + 8*WL.w b 2 + 4

/-- Divide via the bounded binary loop. Its width depends on the accuracy
encoding. The supplied promise height s is only compared against the count. -/
def depthBill (mode : Bool) (he : Bits b (ε:ℝ)) (s : ℕ) :
    Bill (Occ.depth mode ε s) (depthPrice b) := by
  let z := countBill he
  have hz : z.out < 2^(WL.w b 2) := countFits he
  cases mode with
  | false =>
    let t := Machine.split (WL.w b 2) z.out 2
    obtain ⟨v,h⟩ := split_spec hz (show 0 < 2 by decide)
    refine ⟨min s t.1.1,z.ticks+t.2+4,?_,Nat.add_le_add_right (Nat.add_le_add z.within h) _⟩
    unfold t
    rw [v,z.exactOut]
    rfl
  | true =>
    let t := Machine.split (WL.w b 2) (min s z.out - 4) 5
    have hx := (Nat.sub_le (min s z.out) 4).trans_lt ((min_le_right _ _).trans_lt hz)
    obtain ⟨v,h⟩ := split_spec hx (show 0 < 5 by decide)
    refine ⟨t.1.1,z.ticks+t.2+4,?_,Nat.add_le_add_right (Nat.add_le_add z.within h) _⟩
    unfold t
    rw [v,z.exactOut]
    rfl

end GraphRegularity.Occ.Word
