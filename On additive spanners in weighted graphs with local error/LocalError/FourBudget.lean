import LocalError.PackedFour
namespace LocalError.DP
open Bits Bernoulli Finset Ordered
variable {n m : ℕ}

def blockBits (n d : ℕ) :=
  (width n*n*horizon n n (6*d) + width d*n*horizon n d 6)*blocks

theorem bit_limit (n d j : ℕ) : width (stackSize n d j) ≤ blockBits n d*j := by
  apply width_min
  unfold blockBits stackSize labels
  rw [Fintype.card_fin,mul_one,pow_mul,pow_mul,pow_add,pow_mul,pow_mul,pow_mul,pow_mul]
  apply Nat.pow_le_pow_left _ j
  apply Nat.pow_le_pow_left _ blocks
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.pow_le_pow_left (capacity n) _) _)
    (Nat.pow_le_pow_left (Nat.pow_le_pow_left (capacity d) _) _)

def rounds (n p : ℕ) := (n^2).log2+1+(p+1)

theorem confidence (p u z : ℕ)
    (h : (2^(p+1)*128^rounds n p)*z ≤ (128^rounds n p+2^(p+1)*n^2)*u) :
    2^p*z ≤ u := by
  have t : 2^(p+1)*n^2 ≤ 128^rounds n p := by
    apply (Nat.mul_le_mul_left _ Nat.lt_log2_self.le).trans
    rw [mul_comm,← pow_add]
    exact Nat.pow_le_pow_left (by decide : 2 ≤ 128) _
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*128^rounds n p by positivity)
  rw [← mul_assoc,show 2*128^rounds n p*2^p = 2^(p+1)*128^rounds n p by rw [pow_succ]; ring]
  exact h.trans (Nat.mul_le_mul_right _ (by omega))

/-- A selectable failure target for all ordered pairs simultaneously. -/
theorem allPairs (L : Table n) (hc : clean L = true) (hn : 0 < n) (p : ℕ) :
    let j := rounds n p
    let q := p+1
    let d := (fifth n)^2
    ∃ D : Finset (Packed n j q), 2^p*D.card ≤ Fintype.card (Packed n j q) ∧
      ∀ f : Packed n j q, ∃ o, packed L j q f = some o ∧
        o.bits ≤ blockBits n d*j*q ∧
        o.result.samples ≤ j*(blocks*limit n d) ∧
        o.result.slots ≤ j*(blocks*scanLimit n (n/(fifth n)^4)) ∧
        (model L hc).Valid o.result.edges ∧
        o.result.edges.card^5 ≤ (979200*j)^5*n^7 ∧
        (f ∉ D → (model L hc).Spans univ o.result.edges 4) := by
  intro j q d
  obtain ⟨D,he,h⟩ := packed_spec L hc hn univ j q
  have hp : (univ : Finset (Fin n × Fin n)).card = n^2 := by
    rw [card_univ,Fintype.card_prod,Fintype.card_fin,pow_two]
  rw [hp] at he
  refine ⟨D,confidence p _ _ he,?_⟩
  intro f
  obtain ⟨o,ho,⟨hw,he,hs,hb⟩,hv,_,hc',hg⟩ := h f
  exact ⟨o,ho,he.le.trans (Nat.mul_le_mul (bit_limit _ _ _) hw),hs,hb,hv,hc',hg⟩
end LocalError.DP
