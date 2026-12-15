import OnlineReachabilityPreservers.ZoneKestrelBoxes

/-! Clip both incidence projections, spending each tail only once. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Kestrel
open Finset SharedBins
variable {n p M k r q : ℕ} {half : Bool} {rows : Fin p → List (Fin n)}
  {C : Finset (Fin n)} {B : Finset (Fin p)}

def spill {I V : Type*} [Fintype I] (X : I → Finset V) (D : ℕ) :=
  ∑ i, ((X i).card - D)

theorem clip (ss : ∀ i, (rows i).Nodup) (D L : ℕ) :
    ∃ out, (∀ i, (out i).Sublist (rows i)) ∧
      (∀ v, (hits out v).card ≤ D) ∧ (∀ i, (SharedBins.marks out i).card ≤ L) ∧
      mass rows ≤ mass out + spill (hits rows) D + spill (SharedBins.marks rows) L := by
  choose A sub ea using fun v => exists_subset_card_eq
    (s:=hits rows v) (min_le_right D _)
  choose T inc et using fun i => exists_subset_card_eq
    (s:=SharedBins.marks rows i) (min_le_right L _)
  obtain ⟨out,part,ca,ct,lo⟩ := overlap rows ss A T sub inc
  refine ⟨out,part,fun v => (card_le_card (ca v)).trans ((ea v).trans_le (min_le_left ..)),
    fun i => (card_le_card (ct i)).trans ((et i).trans_le (min_le_left ..)),?_⟩
  have one : (∑ v, (A v).card) + spill (hits rows) D = mass rows := by
    rw [← massHits ss,spill,← sum_add_distrib]
    exact sum_congr rfl fun v _ => by rw [ea]; omega
  have two : (∑ i, (T i).card) + spill (SharedBins.marks rows) L = mass rows := by
    rw [spill,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [et,← List.toFinset_card_of_nodup (ss i)]
    unfold SharedBins.marks
    omega
  omega

theorem Failure.plain (h : Failure half n p k M rows) :
    2*mass rows ≤ M + 2*(spill (hits rows) (4*M/n) + spill (SharedBins.marks rows) (4*M/p)) := by
  obtain ⟨out,part,deg,len,kept⟩ := clip h.ss (4*M/n) (4*M/p)
  have pay := (h.sub part).cell univ univ
    (fun v _ => by rw [inter_univ]; exact deg v) (fun i _ => by rw [inter_univ]; exact len i)
  simp only [inter_univ,SharedBins.marks,List.toFinset_card_of_nodup ((h.sub part).ss _),
    card_univ,Fintype.card_fin] at pay
  have bound : 2*mass out ≤ M := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos h.hn h.hp)
    unfold mass
    nlinarith only [pay]
  omega

end OnlineReachabilityPreservers.Kestrel
