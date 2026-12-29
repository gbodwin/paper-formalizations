import Directed.FairLP
noncomputable section
namespace Directed.Fair
open Finset Adaptive Witness
variable {V : Type} [Fintype V] [LinearOrder V]
  {P : Finset (Pair V)} {U : Finset V} {w : Weights V} {B : ℝ}
  {G : V → V → Prop} [DecidableRel G]
/-- A bounded single-demand minimum. Rows are paths with active interiors.
The endpoints may have been selected earlier. -/
theorem rat_bounded {a b : V} {u : V → ℝ}
    (hu : ∀ x, 0 ≤ u x) (hc : ∀ x ∈ U, u x ≤ B) (hf : Far G u a b) (hb : 0 ≤ B)
    (huq : ∀ x, RatVal (u x)) (hbq : RatVal B) :
    ∃ z : V → ℝ, (∀ x, RatVal (z x)) ∧ (∀ x, 0 ≤ z x) ∧ (∀ x ∈ U, z x ≤ 4*B) ∧ Far G z a b ∧
      (∀ x ∉ U, z x = 1) ∧ ∀ t : V → ℝ, (∀ x, 0 ≤ t x) →
      (∀ x ∈ U, t x ≤ 4*B) → Far G t a b → ∑ x ∈ U, z x ≤ ∑ x ∈ U, t x := by
  let rows := univ.filter fun S : Finset V => S ⊆ U ∧ Can G S a b
  let A : V ⊕ ↥rows → V → ℝ := Sum.elim
    (fun x j => if j=x then 1 else 0) (fun S j => if j ∈ S.val then -1 else 0)
  let c : V ⊕ ↥rows → ℝ := Sum.elim (fun _ => 4*B) (fun _ => -1)
  let zeroOut := fun (t : V → ℝ) x => if x ∈ U then t x else 0
  have spec (t : V → ℝ) (ht : ∀ x, 0 ≤ t x) (hu' : ∀ x ∈ U, t x ≤ 4*B)
      (hf' : Far G t a b) : LP.Primal A c (zeroOut t) := by
    constructor
    · intro j; unfold zeroOut; split; exact ht _; exact le_rfl
    intro i
    cases i with
    | inl x =>
      simp [A,c,ite_mul,zeroOut]
      split
      · exact hu' _ (by assumption)
      · positivity
    | inr S =>
      obtain ⟨hs,hcan⟩ := (mem_filter.mp S.property).2
      have e : ∑ x ∈ S.val, zeroOut t x = ∑ x ∈ S.val, t x :=
        sum_congr rfl fun x hx => ite_eq_left (hs hx)
      simpa [A,c,ite_mul,sum_ite_mem,e] using hf' S.val hcan
  have dual : LP.Dual A (fun _ => -1) (fun _ => 0) := by simp [LP.Dual]
  have neg : RatVal (-1) := ⟨-1,by simp⟩
  have rA : ∀ i j, RatVal (A i j) := by
    intro i j; cases i <;> simp only [A,Sum.elim_inl,Sum.elim_inr] <;> split
    · exact rat_one
    · exact rat_zero
    · exact neg
    · exact rat_zero
  have rc : ∀ i, RatVal (c i) := by
    intro i; cases i
    · exact RatVal.mul (show RatVal 4 from ⟨4,by norm_num⟩) hbq
    · exact neg
  have rz : ∀ j, RatVal (zeroOut u j) := by
    intro j; unfold zeroOut; split
    · exact huq _
    · exact rat_zero
  obtain ⟨f,g,hf0,hg,obj,rf⟩ := rational_strong
    (spec u hu (fun x hx => by linarith [hc x hx]) hf) dual rA rc (fun _ => neg) rz (fun _ => rat_zero)
  let z (x : V) := if x ∈ U then f x else 1
  have hn : ∀ x, 0 ≤ z x := by intro x; unfold z; split; exact hf0.1 _; simp
  have zq : ∀ x, RatVal (z x) := by
    intro x; unfold z; split
    · exact rf _
    · exact rat_one
  refine ⟨z,zq,hn,?_,?_,fun x hx => ite_eq_right hx,?_⟩
  · intro x hx
    simpa [z,hx,A,c,ite_mul] using hf0.2 (.inl x)
  · intro S hcan
    by_cases hs : S ⊆ U
    · have e : ∑ x ∈ S, z x = ∑ x ∈ S, f x := sum_congr rfl fun x hx => ite_eq_left (hs hx)
      rw [e]
      simpa [A,c,ite_mul,sum_ite_mem] using hf0.2 (.inr ⟨S,mem_filter.mpr ⟨mem_univ _,hs,hcan⟩⟩)
    obtain ⟨x,hx,hnx⟩ := not_subset.mp hs
    exact (show 1 ≤ z x by simp [z,hnx]).trans (single_le_sum (fun i _ => hn i) hx)
  · intro t ht ht' hf'
    have hh := LP.weak (spec t ht ht' hf') hg
    rw [← obj] at hh
    have e : ∑ x ∈ U, z x = ∑ x ∈ U, f x := sum_congr rfl fun x hx => ite_eq_left hx
    rw [e]
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hf0.1 i)).trans ?_
    simpa [zeroOut,sum_ite_mem] using hh

theorem rational_min (h : OK G P U w B) (hb : 0 ≤ B) 
    (hw : ∀ j ∈ P, ∀ x, RatVal (w j x)) (hbq : RatVal B) :
    ∃ y, (∀ j ∈ P, ∀ x, RatVal (y j x)) ∧ Min G P U B y := by
  choose z hq hz using fun j : ↥P => rat_bounded (h.nn j) (h.cap j) (h.far j) hb (hw _ j.property) hbq
  let y := fun j => if hj : j ∈ P then z ⟨j,hj⟩ else w j
  have e (j : ↥P) : y j.val = z j := by simp [y,j.property]
  refine ⟨y,?_,⟨?_,?_,?_⟩,?_,?_⟩
  · intro j hj; rw [e ⟨j,hj⟩]; exact hq _
  · intro j; rw [e]; exact (hz j).1
  · intro j; rw [e]; exact (hz j).2.1
  · intro j; rw [e]; exact (hz j).2.2.1
  · intro j hj; rw [e ⟨j,hj⟩]; exact (hz ⟨j,hj⟩).2.2.2.1
  · intro t ht
    rw [W_eq,W_eq]
    apply sum_le_sum
    intro j _
    dsimp only
    rw [e]
    exact (hz j).2.2.2.2 _ (ht.nn j) (ht.cap j) (ht.far j)

end Directed.Fair
