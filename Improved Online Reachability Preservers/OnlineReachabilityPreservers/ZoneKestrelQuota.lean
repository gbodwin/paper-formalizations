import OnlineReachabilityPreservers.ZoneKestrelFee

/-! One color on the light side, three on the heavy side. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Kestrel
open Finset SharedBins
variable {n p M k r q : ℕ} {half : Bool} {rows : Fin p → List (Fin n)}
  {C : Finset (Fin n)} {B : Finset (Fin p)}

theorem chooseSide {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V]
    (X : I → Finset V) {D : ℕ} (big : 30 ≤ D) (colors : r = 1 ∨ r = 3)
    (fits : ∀ i, (X i).card ≤ r*D) :
    ∃ (f : V → Fin r) (Y : I → Finset V), (∀ i, Y i ⊆ X i) ∧
      (∀ i b, load (Y i) f b ≤ D) ∧
      (21-r)*(∑ i, (X i).card) ≤ 20*∑ i, (Y i).card := by
  classical
  rcases colors with e|e <;> subst r
  · refine ⟨fun _ => 0,X,fun _ => Subset.rfl,fun i b => ?_,by omega⟩
    exact (card_filter_le ..).trans (by simpa using fits i)
  obtain ⟨f,Y,sub,_,cap,lo⟩ := quota X univ (by decide : 0 < 3) big
  unfold SharedBins.score at lo
  simp_rw [min_eq_right (fits _)] at lo
  exact ⟨f,Y,sub,cap,by omega⟩

theorem massHits (ss : ∀ i, (rows i).Nodup) :
    (∑ v, (hits rows v).card) = mass rows := by
  unfold hits
  rw [sum_occurrences]
  exact sum_congr rfl fun i _ => List.toFinset_card_of_nodup (ss i)

theorem Failure.cost (h : Failure half n p k M rows)
    (off : ∀ v, v ∉ C → hits rows v = ∅)
    (none : ∀ i, i ∉ B → SharedBins.marks rows i = ∅)
    (rr : r = 1 ∨ r = 3) (qq : q = 1 ∨ q = 3)
    (deg : ∀ v, (hits rows v).card ≤ r*(4*M/n))
    (len : ∀ i, (SharedBins.marks rows i).card ≤ q*(4*M/p)) :
    (22-r-q)*(n*p*mass rows) ≤ 5*(r*(p*M*C.card) + q*(n*M*B.card)) := by
  have hd : 30 ≤ 4*M/n := (Nat.le_div_iff_mul_le h.hn).mpr (by have := h.dense; omega)
  have hl : 30 ≤ 4*M/p := (Nat.le_div_iff_mul_le h.hp).mpr (by have := h.long; omega)
  obtain ⟨f,Y,sub,top,pay⟩ := chooseSide _ hd rr deg
  obtain ⟨g,Z,part,cap,cost⟩ := chooseSide _ hl qq len
  obtain ⟨cut,inc,sy,sz,lo⟩ := overlap rows h.ss Y Z sub part
  have fee := (h.sub inc).grid (C:=C) (B:=B) f g
    (fun v m => subset_empty.mp (((sy v).trans (sub v)).trans_eq (off v m)))
    (fun i m => subset_empty.mp (((sz i).trans (part i)).trans_eq (none i m)))
    (fun v a => (card_le_card (filter_subset_filter _ (sy v))).trans (top v a))
    (fun i b => (card_le_card (filter_subset_filter _ (sz i))).trans (cap i b))
  rw [massHits h.ss] at pay
  have sum : (∑ i, (SharedBins.marks rows i).card) = mass rows :=
    sum_congr rfl fun i _ => List.toFinset_card_of_nodup (h.ss i)
  rw [sum] at cost
  have keep : (22-r-q)*mass rows ≤ 20*mass cut := by
    rcases rr with u|u <;> rcases qq with v|v <;> subst r q <;> omega
  nlinarith only [Nat.mul_le_mul_left (n*p) keep,fee]

end OnlineReachabilityPreservers.Kestrel
