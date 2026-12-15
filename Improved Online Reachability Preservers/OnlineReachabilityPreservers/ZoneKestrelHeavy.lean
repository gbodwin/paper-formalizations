import OnlineReachabilityPreservers.ZoneKestrelClip

/-! Sum the contribution of the two heavy sets in two ways. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Kestrel
open Finset SharedBins
variable {n p M k r q : ℕ} {half : Bool} {rows : Fin p → List (Fin n)}
  {C : Finset (Fin n)} {B : Finset (Fin p)}

section
variable {I V : Type*} [Fintype I]

def heavy (X : I → Finset V) (D : ℕ) := univ.filter fun i => D < (X i).card
def bulk (X : I → Finset V) (D : ℕ) := ∑ i ∈ heavy X D, (X i).card

theorem splitBulk [DecidableEq V] (X : I → Finset V) (D : ℕ) (S : Finset V) [Fintype V] :
    bulk X D = (∑ i ∈ heavy X D, (X i ∩ S).card) +
      (∑ i ∈ heavy X D, (X i ∩ Sᶜ).card) := by
  rw [bulk,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sdiff_eq_inter_compl,card_inter_add_card_sdiff]

theorem heavyBill (X : I → Finset V) (D : ℕ) :
    spill X D + D*(heavy X D).card = bulk X D := by
  rw [spill,← sum_subset (subset_univ (heavy X D)) (f:=fun i => (X i).card-D)
    (fun i _ m => Nat.sub_eq_zero_of_le (le_of_not_gt (fun g => m (mem_filter.mpr ⟨mem_univ _,g⟩)))),
    mul_comm D,← smul_eq_mul,← sum_const,← sum_add_distrib]
  exact sum_congr rfl fun i m => Nat.sub_add_cancel (mem_filter.mp m).2.le

theorem ceiling {X : I → Finset V} {D : ℕ} (cap : ∀ i, (X i).card ≤ 3*D) :
    bulk X D ≤ 3*(D*(heavy X D).card) := by
  have := sum_le_sum (s:=heavy X D) fun i _ => cap i
  rw [sum_const,smul_eq_mul] at this
  unfold bulk
  exact this.trans_eq (by ring)

theorem light [DecidableEq I] (X : I → Finset V) (D : ℕ) (i : I) (hi : i ∈ (heavy X D)ᶜ) :
    (X i).card ≤ 1*D := by
  simpa [heavy] using hi
end

theorem Failure.cross (h : Failure half n p k M rows)
    (deg : ∀ v, (hits rows v).card ≤ 3*(4*M/n))
    (len : ∀ i, (SharedBins.marks rows i).card ≤ 3*(4*M/p)) :
    let C := heavy (hits rows) (4*M/n)
    let B := heavy (SharedBins.marks rows) (4*M/p)
    let H := bulk (hits rows) (4*M/n) + bulk (SharedBins.marks rows) (4*M/p)
    9*(n*p*H) ≤ 5*(n*p*M) + 5*(p*M*C.card + n*M*B.card) +
      18*(n*p*mass (box rows C B)) := by
  intro C B H
  have one := h.boxCost (C:=C) (B:=Bᶜ) (r:=3) (q:=1) (Or.inr rfl) (Or.inl rfl)
    (fun v _ => deg v) (light _ _)
  have two := h.boxCost (C:=Cᶜ) (B:=B) (r:=1) (q:=3) (Or.inl rfl) (Or.inr rfl)
    (light _ _) (fun i _ => len i)
  have x := splitBulk (hits rows) (4*M/n) B
  have y := splitBulk (SharedBins.marks rows) (4*M/p) C
  rw [← columns h.ss,← columns h.ss] at x
  rw [← rowsSum h.ss,← rowsSum h.ss] at y
  have cz : C.card + Cᶜ.card = n := by simp
  have bz : B.card + Bᶜ.card = p := by simp
  norm_num at one two
  unfold H
  nlinarith only [one,two,congrArg (n*p*·) x,congrArg (n*p*·) y,
    congrArg (p*M*·) cz,congrArg (n*M*·) bz]

end OnlineReachabilityPreservers.Kestrel
