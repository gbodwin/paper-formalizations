import LocalError.WideBill
namespace LocalError.Raised
open Finset Bernoulli Network SimpleGraph DP Ordered Bits Meter TwoDP
variable {n : ℕ}

/-- Four times each clipped mean uses one extra multiplication per
sample. Count both even on decoder failure as deterministic padding. -/
def budget (n e p : ℕ) := Meter.allowance n e p + 2 * visits n p

def total (L : Table n) (p : ℕ) (o : Outcome n) (b : Bill) :=
  Meter.charge L p o b + 2 * (rounds n p * blocks)
/-- Simultaneous correctness and a deterministic charge ceiling even on exceptional inputs. -/
theorem wide_all_costs (L : Table n) (hc : clean L = true) (hn : 0 < n) (p : ℕ) :
    let j := rounds n p
    let q := p+1
    ∃ D : Finset (Packed n j q), 2^p*D.card ≤ Fintype.card (Packed n j q) ∧
      ∀ f : Packed n j q, ∃ o, wide_packed L j q f = some o ∧
        (model L hc).Valid o.result.edges ∧ o.result.edges.card^5 ≤ (3846400*j)^5*n^7 ∧
        (f ∉ D → (model L hc).Spans univ o.result.edges 4) ∧
        o.bits ≤ wordBits n p*q ∧ o.result.samples ≤ tests n p ∧ o.result.slots ≤ slots n p ∧
        Bill.ok (n-1) o.result.slots (wide_packedBill L j q f) ∧
        total L p o (wide_packedBill L j q f) ≤ budget n L.length p := by
  intro j q
  obtain ⟨D,he,h⟩ := wide_packed_spec L hc hn univ j q
  have hp : (univ : Finset (Fin n × Fin n)).card = n^2 := by
    rw [card_univ,Fintype.card_prod,Fintype.card_fin,pow_two]
  rw [hp] at he
  refine ⟨D,confidence p _ _ he,?_⟩
  intro f
  obtain ⟨o,ho,hb,hv,_,hc',hg⟩ := h f
  have ha := wide_packedBill_ok L hc f ho
  have hd := (fifth_spec hn).2.1
  exact ⟨o,ho,hv,hc',hg,hb.2.1.le.trans (Nat.mul_le_mul (word_bound hd p) hb.1),
    hb.2.2.1.trans (sample_bound hd),hb.2.2.2.trans (scans_bound (Nat.div_le_self _ _)),
    ha,Nat.add_le_add (bounded_cost L hn hb ha)
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right blocks (repeat_bound n p)))⟩
end LocalError.Raised
