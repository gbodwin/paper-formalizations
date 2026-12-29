import Directed.Accounts
noncomputable section
namespace Directed.Adaptive
open Finset Witness
variable {V : Type} [Fintype V] [LinearOrder V]
  {P : Finset (Pair V)} {U : Finset V} {w y : Weights V} {B : ℝ}
  {G : V → V → Prop} [DecidableRel G]

structure Min (G : V → V → Prop) (P : Finset (Pair V)) (U : Finset V)
    (B : ℝ) (y : Weights V) : Prop where
  valid : OK G P U y (4*B)
  outside : ∀ j ∈ P, ∀ x ∉ U, y j x = 1
  best : ∀ z, OK G P U z (4*B) → W P U y ≤ W P U z

/-- A bounded single-demand minimum. Rows are paths with active interiors.
The endpoints may have been selected earlier. -/
theorem bounded_min {a b : V} {u : V → ℝ}
    (hu : ∀ x, 0 ≤ u x) (hc : ∀ x ∈ U, u x ≤ B) (hf : Far G u a b) (hb : 0 ≤ B) :
    ∃ z : V → ℝ, (∀ x, 0 ≤ z x) ∧ (∀ x ∈ U, z x ≤ 4*B) ∧ Far G z a b ∧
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
  obtain ⟨f,g,hf0,hg,obj⟩ := LP.strong
    (spec u hu (fun x hx => by linarith [hc x hx]) hf) dual
  let z (x : V) := if x ∈ U then f x else 1
  have hn : ∀ x, 0 ≤ z x := by intro x; unfold z; split; exact hf0.1 _; simp
  refine ⟨z,hn,?_,?_,fun x hx => ite_eq_right hx,?_⟩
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

theorem exists_min (h : OK G P U w B) (hb : 0 ≤ B) : ∃ y, Min G P U B y := by
  choose z hz using fun j : ↥P => bounded_min (h.nn j) (h.cap j) (h.far j) hb
  let y := fun j => if hj : j ∈ P then z ⟨j,hj⟩ else w j
  have e (j : ↥P) : y j.val = z j := by simp [y,j.property]
  refine ⟨y,⟨?_,?_,?_⟩,?_,?_⟩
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

omit [Fintype V] [DecidableRel G] in
theorem min_zero (v : OK G P U w B) (hb : 0 ≤ B) (m : Min G P U B y)
    (hs : W P U w < 1) : W P U y = 0 := by
  let z (_ : Pair V) (x : V) : ℝ := if x ∈ U then 0 else 1
  have hn (j x) : 0 ≤ z j x := by unfold z; split <;> simp
  have hz : OK G P U z (4*B) := by
    refine ⟨fun j => hn j.val,fun j x hx => by simp [z,hx]; positivity,?_⟩
    intro j S h
    by_cases e : S ⊆ U
    · have h1 := (v.far j _ h).trans
        (sum_le_sum_of_subset_of_nonneg e (fun i _ _ => v.nn j i))
      exact (hs.not_ge (h1.trans (single_le_sum (f := fun p => ∑ x ∈ U, w p x)
        (fun p hp => sum_nonneg fun x _ => v.nn ⟨p,hp⟩ x) j.property))).elim
    obtain ⟨x,hx,hno⟩ := not_subset.mp e
    exact (show 1 ≤ z j.val x by simp [z,hno]).trans (single_le_sum (fun i _ => hn j.val i) hx)
  apply le_antisymm _ (W_nn m.valid)
  exact (m.best z hz).trans_eq (sum_eq_zero fun j _ => sum_eq_zero fun i hi => ite_eq_left hi)

omit [LinearOrder V] [DecidableRel G] in
theorem W_bound (v : OK G P U w B) (hb : 0 ≤ B) :
    W P U w ≤ P.card * ((Fintype.card V:ℝ)*B) := by
  calc
    _ ≤ ∑ _ ∈ P, (Fintype.card V:ℝ)*B := by
      apply sum_le_sum
      intro j hj
      refine (sum_le_sum (s := U) (fun x hx => v.cap ⟨j,hj⟩ x hx)).trans ?_
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) hb
    _ = _ := by simp [nsmul_eq_mul]
end Directed.Adaptive
