import OnlineReachabilityPreservers.PowerProjection
import OnlineReachabilityPreservers.LiftedBoxRows

/-! Nonlinear examples at every cutoff for output-average cleaning. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset

private theorem record_arithmetic {r w M K : ℕ} (pos : 0 < w)
    (big : 10816*r^11 ≤ w) (low : w^7 ≤ 8*M) (high : M^12 ≤ K^11*(w^6*w^6)) :
    13*r^6*w^6 ≤ K := by
  have extra : 8^12*13^11*r^66 ≤ w^6 := calc
    _ ≤ 8^12*13^12*r^66 := Nat.mul_le_mul_right _ (by decide)
    _ = (10816*r^11)^6 := by ring
    _ ≤ w^6 := Nat.pow_le_pow_left big _
  apply (Nat.pow_le_pow_iff_left (by decide : 11 ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 8^12*(w^6*w^6))
  calc
    _ = (8^12*13^11*r^66)*w^78 := by ring
    _ ≤ w^6*w^78 := Nat.mul_le_mul_right _ extra
    _ = (w^7)^12 := by ring
    _ ≤ (8*M)^12 := Nat.pow_le_pow_left low _
    _ ≤ 8^12*(K^11*(w^6*w^6)) := by rw [mul_pow]; exact Nat.mul_le_mul_left _ high
    _ = _ := by ring

/-- For each k ≥ 2 and either convention of bridge exclusion, there
are exact budget pairs whose maximum exceeds each budget by arbitrarily
large factors. The same family maximizes over indexed and literal inputs.
Its cleaned witness uses the output averages. -/
theorem all_cutoffs_large_record_cleaning (half : Bool) {k r w : ℕ}
    (two : 2 ≤ k) (pr : 0 < r) (big : 10816*r^11 ≤ w) :
    ∃ n ≤ w^6, ∃ p ≤ w^6, 0 < n ∧ 0 < p ∧ ∃ paths : Fin p → List (Fin n),
      Function.Injective paths ∧ (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧
      localOrderAdmissible half k paths ∧
      (∀ other : Fin p → List (Fin n), (∀ i, (other i).Nodup) →
        localOrderAdmissible half k other → (∑ i, (other i).length) ≤ ∑ i, (paths i).length) ∧
      13*r^6*w^6 ≤ ∑ i, (paths i).length ∧
      ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
        Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
        localOrderAdmissible half k clean ∧
        (∑ i, (paths i).length) ≤ (18*(25600*(4*(2*4^11)^2)))*(∑ i, (clean i).length) ∧
        (∑ i, (clean i).length) ≤ (∑ i, (paths i).length) ∧ listOutputAverageCaps clean := by
  have pw : 8 ≤ w := by have : 0 < r^11 := (by positivity); omega
  have pos : 0 < w := by omega
  have scale : 0 < w^6 := by positivity
  have dense : 8*w^6 ≤ w^7 := by
    rw [show w^7 = w*w^6 by ring]
    exact Nat.mul_le_mul_right _ pw
  have bound : (w^7)^6 ≤ 512*(w^6*w^6)^3*max (w^6) (w^6) := by
    rw [max_self]
    calc
      _ = 1*(w^6*w^6)^3*w^6 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  obtain ⟨a,ha,b,hb,rows,_,valid,free,low,_,_⟩ :=
    exists_frozen_full_all_of_symmetric_density scale scale dense dense bound
  have active : (pieceIncidences rows univ).Nonempty := by
    apply card_pos.mp
    rw [pieceIncidences_card (fun i => (valid i).2)]
    have : 0 < w^7 := by positivity
    omega
  obtain ⟨⟨i,x⟩,_⟩ := active
  have legal : localOrderAdmissible half k rows := by
    have full : BridgeFree (SourceAudit.BeforeIn rows) k := fun j _ => free j
    cases half
    · exact full
    · exact full.halfFree
  obtain ⟨n,hn,p,hp,pn,pp,paths,ss,ok,top,high,_,record,best⟩ :=
    exists_large_power_record half k 11 scale scale
  have mass := record_arithmetic pos big low
    (best a ha b hb (Nat.zero_lt_of_lt x.isLt) (Nat.zero_lt_of_lt i.isLt) rows
      (fun j => (valid j).2) legal)
  have long : (11+1)*p < ∑ i, (paths i).length := by
    have more : 13*w^6 ≤ 13*r^6*w^6 :=
      Nat.mul_le_mul_right _ (by have : 0 < r^6 := (by positivity); omega)
    omega
  obtain ⟨dist,ne,v,hv,q,hq,out,distinct,present,simple,allowed,retain,under,caps⟩ :=
    power_record_literal_cleaning (by decide : 0 < 11) two pn pp paths ss ok high long record
  exact ⟨n,hn,p,hp,pn,pp,paths,dist,fun j => ⟨ne j,ss j⟩,ok,top,mass,
    v,hv,q,hq,out,distinct,fun j => ⟨present j,simple j⟩,allowed,retain,under,caps⟩

end OnlineReachabilityPreservers
