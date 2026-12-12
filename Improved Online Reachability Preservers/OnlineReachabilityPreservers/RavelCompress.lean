import OnlineReachabilityPreservers.RavelRank

/-! One original block can meet at most two blocks after a sublist repair. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Ravel
open Finset
variable {n L : ℕ} {small large : List (Fin n)}

private theorem near (pos : 0 < L) (sub : small.Sublist large) (nd : large.Nodup)
    {a b} (ha : a ∈ small) (hb : b ∈ small) (same : large.idxOf a/L = large.idxOf b/L) :
    small.idxOf a / L ≤ small.idxOf b / L + 1 := by
  obtain ⟨embed, embeds⟩ := List.sublist_iff_exists_orderEmbedding_getElem?_eq.mp sub
  have rank (v) (on : v ∈ small) : embed (small.idxOf v) = large.idxOf v := by
    have someV := (embeds (small.idxOf v)).symm.trans (List.getElem?_idxOf on)
    obtain ⟨bound,value⟩ := List.getElem?_eq_some_iff.mp someV
    exact (nd.idxOf_getElem _ bound).symm.trans (congrArg large.idxOf value)
  have stop := Nat.lt_mul_div_succ (large.idxOf a) pos
  rw [same,Nat.mul_add,Nat.mul_one] at stop
  have inside := Nat.mul_div_le (large.idxOf b) L
  have gap := embed.strictMono.add_le_nat L (small.idxOf b)
  rw [rank b hb] at gap
  have close : small.idxOf a ≤ small.idxOf b + L := by
    apply embed.le_iff_le.mp
    rw [rank a ha,add_comm (small.idxOf b)]
    omega
  exact (Nat.div_le_div_right close).trans_eq (Nat.add_div_right _ pos)

theorem compress (pos : 0 < L) (sub : small.Sublist large) (nd : large.Nodup)
    (s b : Finset ℕ)
    (witness : ∀ k ∈ s, ∃ t ∈ small, small.idxOf t/L = k ∧ large.idxOf t/L ∈ b) :
    s.card ≤ 2*b.card := by
  classical
  have maps (k) (h : k ∈ s) : ∃ j ∈ b, ∃ t ∈ small, small.idxOf t/L = k ∧ large.idxOf t/L = j := by
    obtain ⟨t,ht,eq,hit⟩ := witness k h
    exact ⟨_,hit,t,ht,eq,rfl⟩
  choose! tag good using maps
  rw [← card_range 2,← card_product]
  apply card_le_card_of_injOn (fun k => (k%2,tag k))
  · exact fun k hk => mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt k (by decide)),(good k hk).1⟩
  intro i hi j hj eq
  obtain ⟨parity,same⟩ := Prod.mk.inj eq
  obtain ⟨a,ha,e,f⟩ := (good i hi).2
  obtain ⟨b,hb,g,h⟩ := (good j hj).2
  have share := f.trans (same.trans h.symm)
  have ij := near pos sub nd ha hb share
  have ji := near pos sub nd hb ha share.symm
  omega

end OnlineReachabilityPreservers.Ravel
