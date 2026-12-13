import OnlineReachabilityPreservers.ReturnPairs

/-! Fractionally cover the possible landing vertices of each early return.
The cover is tested in the original family. Continuations may be counted
in any clipped family, even if it omits the landing or the entire return. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Interior
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {V : Type*} [LinearOrder V] [Fintype V] {p h D L : ℕ} {rows kept : Fin p → List V}

open scoped Classical
noncomputable def land (rows : Fin p → List V) (h : ℕ) (t : Fin p × V) : Finset V :=
  univ.filter fun x => Before rows t.1 x t.2 ∧
    ∃ a, Route rows t.2 x a ∧ a.Nodup ∧ (∀ r ∈ a, r < t.1) ∧ a.length ≤ h

theorem pay_start (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (kept i).Sublist (rows i))
    (large : 2 ≤ h) (free : HalfBridgeFree (Before rows) (h+4))
    (rich : ∀ j z, z ∈ kept j → D+2 ≤ (Harbor.pool rows z j).card) (L : ℕ) (x : V) :
    ((far kept h D L).filter fun t => x ∈ land rows h t).card * (D*L*D) ≤ (h-1)*p := by
  let B := (far kept h D L).filter fun t => x ∈ land rows h t
  have ret (t : B) := (mem_filter.mp (mem_filter.mp t.property).2).2
  have wide (t : B) := (mem_filter.mp (mem_filter.mp t.property).1).2.1
  simpa only [sum_const,card_univ,Fintype.card_coe,smul_eq_mul,B] using
    weighted_pairs ss sub large free x B (fun _ => D) (fun _ => L) (fun _ => D)
      ret wide (fun _ j z _ step => rich j z step.2.1)

theorem pay_all (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (kept i).Sublist (rows i))
    (large : 2 ≤ h) (free : HalfBridgeFree (Before rows) (h+4))
    (rich : ∀ j z, z ∈ kept j → D+2 ≤ (Harbor.pool rows z j).card) (L : ℕ) (w : V → ℕ) :
    (∑ t ∈ far kept h D L, ∑ x ∈ land rows h t, w x) * (D*L*D) ≤
    (∑ x, w x) * ((h-1)*p) := by
  let B := far kept h D L
  have exchange : (∑ t ∈ B, ∑ x ∈ land rows h t, w x) =
      ∑ x, w x * (B.filter fun t => x ∈ land rows h t).card := by
    calc
      _ = ∑ t ∈ B, ∑ x, if x ∈ land rows h t then w x else 0 := by
        apply sum_congr rfl
        intro t _
        rw [← sum_filter, show univ.filter (fun x => x ∈ land rows h t) = land rows h t by ext; simp]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro x _
        rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
  rw [exchange,sum_mul,sum_mul]
  exact sum_le_sum fun x _ => by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (pay_start ss sub large free rich L x)

theorem land_mono (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (kept i).Sublist (rows i))
    (t : Fin p × V) : land kept h t ⊆ land rows h t := by
  intro x hx
  obtain ⟨step,a,ret,nd,early,len⟩ := (mem_filter.mp hx).2
  exact mem_filter.mpr ⟨mem_univ _,listBefore_of_sublist (ss _) (sub _) step,
    a,ret.lift ss sub,nd,early,len⟩

/-- Price every terminal still admitting an early return after the deletions,
using any of its original landing vertices. -/
def Covers (rows : Fin p → List V) (h : ℕ) (E : Finset (Fin p × V))
    (w : V → ℕ) (fee : Fin p × V → ℕ) (quota : ℕ) : Prop :=
  ∀ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) →
    (∀ i v, v ∈ kept i → (i,v) ∉ E) →
    ∀ t, (land kept h t).Nonempty → quota ≤ (∑ x ∈ land rows h t, w x) + fee t

theorem covered (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (kept i).Sublist (rows i))
    (large : 2 ≤ h) (free : HalfBridgeFree (Before rows) (h+4))
    (rich : ∀ j z, z ∈ kept j → D+2 ≤ (Harbor.pool rows z j).card) (L : ℕ)
    {w : V → ℕ} {fee : Fin p × V → ℕ} {quota : ℕ} {E : Finset (Fin p × V)}
    (avoid : ∀ i v, v ∈ kept i → (i,v) ∉ E) (cov : Covers rows h E w fee quota) :
    (far kept h D L).card * quota * (D*L*D) ≤
    (∑ x, w x) * ((h-1)*p) + (∑ t, fee t) * (D*L*D) := by
  let B := far kept h D L
  have cost : B.card * quota ≤ (∑ t ∈ B, ∑ x ∈ land rows h t, w x) + (∑ t, fee t) := by
    apply le_trans _ (Nat.add_le_add le_rfl (sum_le_sum_of_subset (subset_univ B)))
    rw [← sum_add_distrib,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro t inside
    obtain ⟨x,a,step,ret,nd,early,len⟩ := (mem_filter.mp inside).2.2
    exact cov kept sub avoid t ⟨x,mem_filter.mpr ⟨mem_univ _,step,a,ret,nd,early,len⟩⟩
  apply (Nat.mul_le_mul_right (D*L*D) cost).trans
  rw [add_mul]
  exact Nat.add_le_add (pay_all ss sub large free rich L w) le_rfl

end OnlineReachabilityPreservers.Detour.Interior
