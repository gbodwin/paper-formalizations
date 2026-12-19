import OnlineReachabilityPreservers.PeakTrim

/-! Count all positions strictly inside a backward two-step return.
Different positions can use different witnesses. -/
set_option autoImplicit false
noncomputable section
namespace OnlineReachabilityPreservers.PeakCount
open Finset HalfCrossing
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows : Fin p → List (Fin n)}

def interior (rows : Fin p → List (Fin n)) (z : Fin n) (a : Fin p) : Finset (Fin n) :=
  univ.filter fun x => Before rows a x z ∧
    ∃ (v m : Fin n) (d e : Fin p), d ≠ e ∧ d ≠ a ∧ e ≠ a ∧
      Before rows d z v ∧ Before rows e v m ∧ Before rows a m x

def span (rows : Fin p → List (Fin n)) (z : Fin n) (a : Fin p) :=
  (interior rows z a).card

theorem pay (one : Unique rows) (z : Fin n) (s : Finset (Fin p))
    (i : Fin p) (low : ∀ j ∈ s, i ≤ j) :
    span rows z i * residual (span rows z) s ≤ ∑ j, (box rows (z,i,j)).card := by
  have each (x) (hx : x ∈ interior rows z i) :
      residual (span rows z) s ≤
        ∑ j, ((box rows (z,i,j)).filter fun e => e.2 = x).card := by
    obtain ⟨_,xz,v,m,d,e,de,di,ei,zv,vm,mx⟩ := mem_filter.mp hx
    have cap : ({i,d} : Finset (Fin p)).card ≤ 2 :=
      (card_insert_le ..).trans (Nat.succ_le_succ (card_singleton _).le)
    refine (remove_le (span rows z) s cap).trans ?_
    refine le_trans ?_ (sum_le_sum_of_subset (subset_univ (s \ {i,d})))
    apply sum_le_sum
    intro j hj
    obtain ⟨on,off⟩ := mem_sdiff.mp hj
    simp only [mem_insert,mem_singleton,not_or] at off
    apply card_le_card_of_injOn (fun y => (y,x))
    · intro y hy
      have yz := (mem_filter.mp hy).2.1
      have ej : e ≠ j := by
        rintro rfl
        have same := one ei vm.2.1 mx.1 yz.2.1 xz.2.1
        exact (lt_trans mx.2.2 xz.2.2).ne (congrArg (rows i).idxOf same)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,⟨xz,yz,(low j on).lt_of_ne (Ne.symm off.1)⟩,
        v,m,d,e,zv,vm,mx,de,di,ei,(Ne.symm off.2),ej⟩,rfl⟩
    exact fun _ _ _ _ eq => congrArg Prod.fst eq
  have h := sum_le_sum each
  rw [sum_const,smul_eq_mul,sum_comm (s := interior rows z i)] at h
  apply h.trans
  apply sum_le_sum
  intro j _
  rw [sum_card_fiberwise_eq_card_filter]
  exact card_filter_le ..

theorem sum_sq (one : Unique rows) (free : HalfBridgeFree (Before rows) 6) :
    (∑ z, residual (span rows z) univ ^ 2) ≤ 2*(missed rows).card := by
  refine le_trans ?_ (Nat.mul_le_mul_left 2 (area one free))
  simp only [Key,Fintype.sum_prod_type,mul_sum]
  apply sum_le_sum
  intro z _
  have h := squared (span rows z) (fun i => ∑ j, (box rows (z,i,j)).card) univ
    (fun s _ i _ low => pay one z s i low)
  simpa only [mul_sum] using h

end OnlineReachabilityPreservers.PeakCount
