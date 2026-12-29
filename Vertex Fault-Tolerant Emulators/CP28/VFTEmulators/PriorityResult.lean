import VFTEmulators.PriorityGlobal
namespace VFTEmulators.Online.Priority
open Finset
noncomputable section
variable {m d s A : ℕ}
open scoped Classical

def lifts (T : Finset (Grouped s m d)) :=
  univ.filter fun w => project w ∈ T

theorem lift_count (T : Finset (Grouped s m d)) (p : Grouped s m d) :
    (lifts T).card = T.card * (univ.filter fun w => project w = p).card := by
  unfold lifts
  have eq := sum_card_fiberwise_eq_card_filter (univ : Finset (World s m d)) T project
  refine Eq.trans ?_ (eq.symm.trans ?_)
  · congr 2
  calc
    _ = ∑ _j ∈ T, (univ.filter fun w => project w = p).card :=
      sum_congr rfl fun j _ => equal_fibers j p
    _ = _ := by rw [sum_const,Nat.nsmul_eq_mul]

theorem lift_bound (T : Finset (Grouped s m d)) (a b : ℕ)
    (p : Grouped s m d) (bound : a*T.card ≤ b*Fintype.card (Grouped s m d)) :
    a*(lifts T).card ≤ b*Fintype.card (World s m d) := by
  have full := lift_count univ p
  have hu : lifts (univ : Finset (Grouped s m d)) = univ := by
    ext; simp [lifts]
  rw [hu,card_univ,card_univ] at full
  rw [lift_count T p,full,← mul_assoc,← mul_assoc]
  exact Nat.mul_le_mul_right _ bound

theorem lifts_iff (w : World s m d) :
    w ∈ lifts (allPass s m d A) ↔ ∀ j,
      (plan m).Good (ledger (restrict w.1 j) (w.2 j)) A := by
  constructor
  · intro h
    exact (mem_filter.mp (mem_filter.mp h).2).2
  intro h
  exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,h⟩⟩

/-- A single uniform permutation of all s(m+6) vertices, independent of the
tapes. Run the component schedules with the global sampling scale. -/
theorem global_failure (C L M : ℕ) :
    ∃ s : ℕ, 2 ≤ s ∧ M ≤ s ∧
      let m := leaves s
      let n := Fintype.card (Fin s × Node m)
      let d := 2*s^2
      let A := C*(Nat.clog 2 n)^L*2*d^2
      let N := Fintype.card (World s m d)
      n = 4*s^6 ∧ d^3 = 2*n ∧ 0 < N ∧
      (∀ w : World s m d, ∀ j, actual (restrict w.1 j) (w.2 j)) ∧
      4^s * (lifts (allPass s m d A)).card ≤ 3^s * N := by
  obtain ⟨s,hs,big,sz,ds,pos,_,bound⟩ := amplified_failure C L M
  obtain ⟨p⟩ := Fintype.card_pos_iff.mp pos
  refine ⟨s,hs,big,sz,ds,?_,fun _ _ => realized _ _,lift_bound _ _ _ p bound⟩
  exact Fintype.card_pos_iff.mpr ⟨Fintype.equivFin _,fun j => (p j).2⟩

end
end VFTEmulators.Online.Priority
