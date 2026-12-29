import Better.Fields
import Better.Parameters

namespace Better
open Layers

/-- The actual overlay of a globally consistent all-pairs scheme. -/
def LowerWitness (n p : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (P : Finset (V × V))
    (π : Scheme G) (H : SimpleGraph V),
    Fintype.card V = n ∧ P.card = p ∧ Consistent π ∧
    H.edgeSet = overlay π P ∧ H ≤ G ∧
    (∀ a ∈ P, H.edist a.1 a.2 = G.edist a.1 a.2) ∧
    min (n^2 + n*p^2) (n^2*p) ≤ 128*H.edgeSet.ncard^2

theorem layered_witness {n p l : ℕ} {W : Type} [Fintype W] (hl : 0 < l)
    (d : W) (L : Lines l W) (size : (l+1)*Fintype.card W = n)
    (hp : p ≤ n^2)
    (count : ∀ m, min p (Fintype.card W ^ 2)*l ≤ m →
      min (n^2 + n*p^2) (n^2*p) ≤ 128*m^2) : LowerWitness n p := by
  obtain ⟨π,P,con,card,b⟩ := layered hl d L p (by rw [size]; exact hp)
  obtain ⟨H,eq,sub,pres⟩ := overlay_preserves π P
  refine ⟨Point l W,inferInstance,graph l W,P,π,H,?_,card,con,eq,sub,pres,?_⟩
  · unfold Point
    rw [Fintype.card_prod,Fintype.card_fin,size]
  · rw [eq]
    exact count _ b

/-- Every demand cardinality is realized exactly on each graph size 4^k,
using a width-one path or affine lines over a finite field. -/
theorem theorem_six {k n p : ℕ} (hk : 0 < k) (hn : n = 2^(2*k))
    (hp : p ≤ n^2) : LowerWitness n p := by
  have low : 2 ≤ n := by
    rw [hn]
    exact (show 2 ≤ (2:ℕ)^1 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  by_cases h : p^2 < n
  · apply layered_witness (l := n-1) (by omega) () (thin _) _ hp
    · rw [Fintype.card_unit]
      intro m cnt
      by_cases z : p = 0
      · simp [z]
      exact small_count low (by omega) h cnt
    · rw [Fintype.card_unit,mul_one,Nat.sub_add_cancel (by omega)]
  have pos : 0 < p := by
    by_contra! he
    have hz : p = 0 := by omega
    simp [hz] at h
    omega
  push Not at h
  obtain ⟨t,l,ht,hl,q,size,pu,qu⟩ := scale hk hn hp
  obtain ⟨W,inst,card,⟨d⟩,⟨L⟩⟩ := field_width ht q
  refine layered_witness hl d L (by rw [card]; exact size) hp ?_
  rw [card]
  intro m cnt
  exact large_count (by omega) pos h hl size pu qu cnt

/-- Theorem 1. Arbitrarily large common sizes for every feasible demand
count. Ordered pairs and diagonal demands are allowed. -/
theorem theorem_one (N : ℕ) :
    ∃ n > N, ∀ p ≤ n^2, LowerWitness n p := by
  refine ⟨2^(2*(N+1)),?_,fun _ hp => theorem_six (Nat.succ_pos N) rfl hp⟩
  have h : 2*(N+1) < 2^(2*(N+1)) := Nat.lt_pow_self (by decide)
  omega
end Better
