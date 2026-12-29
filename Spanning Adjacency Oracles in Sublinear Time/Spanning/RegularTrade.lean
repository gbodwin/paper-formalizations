import Spanning.RegularFactors
import Spanning.FairRegular

namespace Spanning.Price
open Scales Regular Finset
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]
  {n : ℕ} {D C r : K} {I : Input n}

def Limits (m : Mode) (I : Input n) (r e : K) (t : ℕ) (q : Memory.CPU.Task (Regular.Query n)) :=
  (q.steps:K) ≤ t*(n*r) ∧ ∃ H, Decodes m I q.val H ∧
    Spanner I.graph H (distanceFactor m) ∧ (H.card:K) ≤ e

theorem seed_limit (hn : 1 < n) (C : K) (rp : 1 ≤ r) :
    ∃ b : ℕ, Fintype.card (Seed n C r) = 2^b ∧ (b:K) ≤ (workFactor ⌈C⌉₊ n:K)*(n*r) := by
  obtain ⟨b,h,e⟩ := regular_tape n ⌈C⌉₊ ⌈r⌉₊
  refine ⟨b,e,?_⟩
  have a := (Nat.cast_le (α := K)).mpr h
  have t := cap_ok hn C rp
  have u := regular_fee hn C rp
  linarith

open Classical in
theorem trade_regular (m : Mode) (hn : 1 < n) (p : Parameters I.graph D C r) :
    let c := ⌈C⌉₊
    n^21*(univ.filter fun x : Seed n C r =>
      ¬Limits m I r ((edgeFactor m c n:K)*baseSize m n D r)
        (workFactor c n) (runReal m p x)).card ≤ Fintype.card (Seed n C r) := by
  intro c
  apply le_trans _ (regular_runtime m hn p)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro x hx
  obtain ⟨mem,bad⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨mem,?_⟩
  rintro ⟨t,H,d,g⟩
  exact bad ⟨t.trans ((le_add_of_nonneg_right zero_le_one).trans (regular_fee hn C p.rp)),
    H,d,size_factor p g⟩

open Classical in
theorem root_regular (m : Mode) (hn : 1 < n) (p : Band I.graph D C)
    (rp : 1 ≤ r) (eq : Root m r n) :
    let c := ⌈C⌉₊
    n^21*(univ.filter fun x : Seed n C r =>
      ¬Limits m I r ((rootFactor m c n:K)*(n*r))
        (workFactor c n) (runRoot m p rp x)).card ≤ Fintype.card (Seed n C r) := by
  intro c
  apply le_trans _ (root_runtime hn p rp m eq)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro x hx
  obtain ⟨mem,bad⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨mem,?_⟩
  rintro ⟨t,H,d,g⟩
  exact bad ⟨t.trans (regular_fee hn C rp),H,d,root_factor p rp g⟩

end Spanning.Price
