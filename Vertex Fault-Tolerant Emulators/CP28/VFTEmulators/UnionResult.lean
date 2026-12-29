import VFTEmulators.UnionLegal
import VFTEmulators.UnionMass
import VFTEmulators.UnionCoins

namespace VFTEmulators.Online.Union
open Finset Priority
noncomputable section
variable {s m d A : ℕ}
open scoped Classical

/-- Every pre-insertion counter sum on a single concatenated schedule.
The uniform sample space includes all global coin coordinates. -/
def successSet (s m d A : ℕ) :=
  univ.filter fun w : Trial s m d => (joined s m).Good (history w) A

theorem success_set_eq (s m d A : ℕ) :
    successSet s m d A = preimage (lifts (allPass s m d A)) := by
  ext w
  rw [successSet,preimage,mem_filter,mem_filter,event_iff]

theorem transfer (p : World s m d)
    (h : 4^s * (lifts (allPass s m d A)).card ≤ 3^s * Fintype.card (World s m d)) :
    4^s * (successSet s m d A).card ≤ 3^s * Fintype.card (Trial s m d) := by
  rw [success_set_eq]
  exact count_bound _ _ _ p h

theorem full_pos (p : World s m d) : 0 < Fintype.card (Trial s m d) :=
  Fintype.card_pos_iff.mpr ⟨p.1,fill p⟩

theorem finite_union_bound (hs : 2 ≤ s) (ha : A ≤ s^5) :
    let m := leaves s
    let n := Fintype.card (Vertex s m)
    let d := 2*s^2
    let N := Fintype.card (Trial s m d)
    n = 4*s^6 ∧ d^3 = 2*n ∧ 0 < N ∧
    (∀ w : Trial s m d, execution w) ∧
    4^s * (successSet s m d A).card ≤ 3^s * N := by
  obtain ⟨size,ds,pos,_,bound⟩ := amplified hs ha
  obtain ⟨w⟩ := Fintype.card_pos_iff.mp pos
  let p : World s (leaves s) (2*s^2) := (Fintype.equivFin _,fun j => (w j).2)
  exact ⟨size,ds,full_pos p,forward,transfer p (lift_bound _ _ _ w bound)⟩

/-- Lemma 2.3 fails with probability at least 1-(3/4)^s on arbitrarily
large disjoint unions under a single independent uniform vertex ranking,
with the exact parameter d³ = f n. -/
theorem concatenated_failure (C L M : ℕ) :
    ∃ s : ℕ, 2 ≤ s ∧ M ≤ s ∧
      let m := leaves s
      let n := Fintype.card (Vertex s m)
      let d := 2*s^2
      let A := C*(Nat.clog 2 n)^L*2*d^2
      let N := Fintype.card (Trial s m d)
      n = 4*s^6 ∧ d^3 = 2*n ∧ 0 < N ∧
      (∀ w : Trial s m d, execution w) ∧
      4^s * (successSet s m d A).card ≤ 3^s * N := by
  obtain ⟨s,hs,big,sz,ds,pos,_,bound⟩ := global_failure C L M
  obtain ⟨p⟩ := Fintype.card_pos_iff.mp pos
  exact ⟨s,hs,big,sz,ds,full_pos p,forward,transfer p bound⟩

end
end VFTEmulators.Online.Union
