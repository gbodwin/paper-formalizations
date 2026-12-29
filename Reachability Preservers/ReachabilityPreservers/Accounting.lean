import ReachabilityPreservers.Paint

namespace ReachabilityPreservers.Uniform
open Finset
open scoped Classical
variable {V : Type*} [DecidableEq V] {G P : Graph V} {S : Finset V} {rank : V → ℕ} {b k : ℕ}

noncomputable def energy (G : Graph V) (S : Finset V) :=
  G.card*S.card + (active G S).card

theorem energy_step (S : Finset V) {e : V × V} (he : e ∈ G) :
    scans S [] G e + energy (G.erase e) S = energy G S := by
  have eq := card_sdiff_add_card_eq_card (active_mono (erase_subset e G) S)
  have v := congrArg (fun a => a*S.card) (card_erase_add_one he)
  simp only [add_mul,one_mul] at v
  unfold scans energy
  omega

omit [DecidableEq V] in
theorem energy_bound (G : Graph V) (S : Finset V) : energy G S ≤ 2*G.card*S.card := by
  have t : (active G S).card ≤ S.card*G.card :=
    (card_filter_le _ _).trans (card_product _ _).le
  unfold energy
  nlinarith

/-- k random draws, synchronous ticks through the winning tick, equally many
rollback slots, then k replicas of the winning transaction. -/
noncomputable def raceCharge (G : Graph V) (S : Finset V) (x : Fin k → V × V) (e : V × V) :=
  k + 2 * (∑ i, min (scans S [] G (x i)) (scans S [] G e)) + k * scans S [] G e

noncomputable def failedCharge (G : Graph V) (S : Finset V) (x : Fin k → V × V) :=
  k + ∑ i, scans S [] G (x i)

theorem race_le (G : Graph V) (hs : 0 < S.card) (x : Fin k → V × V) (e : V × V) :
    raceCharge G S x e ≤ 4*k*scans S [] G e := by
  have h : (∑ i, min (scans S [] G (x i)) (scans S [] G e)) ≤ k*scans S [] G e := by
    simpa using sum_le_sum (s := univ) (fun i => fun _ => min_le_right (scans S [] G (x i)) (scans S [] G e))
  have p : 1 ≤ scans S [] G e := by unfold scans; omega
  unfold raceCharge
  nlinarith [Nat.mul_le_mul_left k p]

theorem failed_le (hs : 0 < S.card) (x : Fin k → V × V) (hx : x ∈ samples k G) :
    failedCharge G S x ≤ 2*k*energy G S := by
  have h (i : Fin k) : scans S [] G (x i) ≤ energy G S := by
    have := energy_step S (Fintype.mem_piFinset.mp hx i)
    omega
  have u : ∑ i, scans S [] G (x i) ≤ k*energy G S := by
    simpa using sum_le_sum (s := univ) (fun i _ => h i)
  have z : k ≤ ∑ i, scans S [] G (x i) := by
    simpa using sum_le_sum (s := univ) (fun i _ =>
      show 1 ≤ scans S [] G (x i) by unfold scans; omega)
  unfold failedCharge
  nlinarith

/-- Slot budget per incoming arc. One build entry per level, two alignment
loops, two convergence lookups plus a comparison per level, and fixed fields.
The reservation is per input edge, also for skipped candidates. -/
def arcSlots (b : ℕ) := 10*b+12
noncomputable def auditCharge (G P : Graph V) (rank : V → ℕ) (b : ℕ) (S : Finset V) :=
  G.card*S.card*arcSlots b + P.card + ∑ s ∈ S, (Jump.marked G P rank b s).2

def auditBound (G P : Graph V) (b : ℕ) (S : Finset V) :=
  G.card*S.card*(arcSlots b+1) + 2*P.card

theorem audit_le (dag : Ranked G rank) (width : ∀ v, rank v < 2^b)
    (src : ∀ z ∈ P, z.1 ∈ S) :
    auditCharge G P rank b S ≤ auditBound G P b S := by
  have h := (Jump.detect_spec dag width S src).2
  unfold auditCharge auditBound
  nlinarith

noncomputable def budget (G P : Graph V) (b k : ℕ) (S : Finset V) :=
  4*k*energy G S + auditBound G P b S

theorem pay {e : V × V} (he : e ∈ G) (hs : 0 < S.card) (x : Fin k → V × V) :
    raceCharge G S x e + budget (G.erase e) P b k S ≤ budget G P b k S := by
  have le : auditBound (G.erase e) P b S ≤ auditBound G P b S := by
    unfold auditBound
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (card_le_card (erase_subset _ _)))) _
  unfold budget
  nlinarith only [race_le G hs x e, le, congrArg (fun n => 4*k*n) (energy_step S he)]

omit [DecidableEq V] in
theorem budget_le (G P : Graph V) (b k : ℕ) (S : Finset V) :
    budget G P b k S ≤ (8*k + 10*b + 13)*G.card*S.card + 2*P.card := by
  unfold budget auditBound arcSlots
  nlinarith only [Nat.mul_le_mul_left (4*k) (energy_bound G S)]

end ReachabilityPreservers.Uniform
