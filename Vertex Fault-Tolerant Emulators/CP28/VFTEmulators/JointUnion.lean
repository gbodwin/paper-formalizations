import VFTEmulators.CheckpointTwentyFour

namespace VFTEmulators.Bern
open Finset
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 800000

variable {α I : Type} [DecidableEq α] {S : Finset α} {p : ℝ}
theorem combine [Fintype I] (hp : 0 ≤ p) (lp : p ≤ 1)
    (P : I → Finset α → Prop) (Q : Finset α → Prop) {b : ℝ}
    (win : ∀ A, (∀ i, P i A) → Q A)
    (each : ∀ i, 1-b ≤ prob S p (P i)) :
    1-Fintype.card I*b ≤ prob S p Q := by
  let bad := fun i A => if P i A then (0:ℝ) else mass S p A
  have small (i : I) : ∑ A ∈ S.powerset, bad i A ≤ b := by
    have e : (∑ A ∈ S.powerset, bad i A) + prob S p (P i) = 1 := by
      rw [← total S p];unfold prob; rw [← sum_add_distrib]
      apply sum_congr rfl
      intro A _
      by_cases h : P i A <;> simp [bad,h]
    linarith only [e,each i]
  have a : 1 ≤ prob S p Q + ∑ i, ∑ A ∈ S.powerset, bad i A := by
    rw [← total S p,sum_comm (s:=univ) (t:=S.powerset)]
    unfold prob;rw [← sum_add_distrib]
    apply sum_le_sum
    intro A _
    have z (i : I) (_ : i ∈ univ) : 0 ≤ bad i A := by
      unfold bad;split
      · exact le_rfl
      exact nonneg _ _ hp lp
    by_cases h : Q A
    · simpa [h] using sum_nonneg z
    obtain ⟨i,m⟩ := not_forall.mp (mt (win A) h)
    simpa [h,bad,m] using single_le_sum z (mem_univ i)
  rw [sub_le_iff_le_add]
  apply a.trans
  exact add_le_add le_rfl (by simpa using sum_le_sum (s:=univ) (fun i _ => small i))

variable {V : Type} [DecidableEq V] [Fintype V] {f : ℕ}
abbrev Key (V : Type) (f : ℕ) := (Fin f → V) × V × V
def unpack (i : Key V f) := (univ.image i.1).erase i.2.1

theorem pack (F : Finset V) (hf : F.card ≤ f) (x y : V) (hx : x ∉ F) :
    ∃ c : Fin f → V, unpack (c,x,y) = F := by
  obtain ⟨a,rfl⟩ := encodable F hf
  refine ⟨fun i => (a i).getD x,?_⟩
  ext z
  by_cases k : z = x
  · subst z;simp [unpack,hx]
  simp only [unpack,mem_erase,Ne,k,not_false_eq_true,true_and,mem_image,mem_univ,decode,mem_filter]
  apply exists_congr
  intro i
  cases a i <;> simp [Ne.symm k]

omit [DecidableEq V] in
theorem cases_count (V : Type) [Fintype V] (f : ℕ) :
    Fintype.card (Key V f) = Fintype.card V ^ (f+2) := by
  simp [Key,pow_add,pow_two]

end
end VFTEmulators.Bern
