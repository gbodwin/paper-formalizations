import PathDiscrepancy.Counting
import Mathlib.Data.Fintype.Powerset

/-! Corrected §9. Use only finite additivity on measurable events. Neither
the output type nor the support of the mechanism has to be finite. -/
namespace PathDiscrepancy.Reconstruction
open Finset
variable {Ω X J R : Type*}

structure Events (Ω : Type*) where
  ok : Set Ω → Prop
  empty : ok ∅
  whole : ok Set.univ
  compl : ∀ A, ok A → ok Aᶜ
  union : ∀ A B, ok A → ok B → ok (A ∪ B)
  inter : ∀ A B, ok A → ok B → ok (A ∩ B)

variable {E : Events Ω}

theorem Events.all (E : Events Ω) (S : Finset J) (A : J → Set Ω)
    (h : ∀ i, E.ok (A i)) : E.ok {o | ∀ i ∈ S, o ∈ A i} := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using E.whole
  | @insert i S _ ih =>
    have eq : {o | ∀ j ∈ insert i S, o ∈ A j} = A i ∩ {o | ∀ j ∈ S, o ∈ A j} := by
      ext o
      simp
    rw [eq]
    exact E.inter _ _ (h i) ih

variable [CommRing R] [LinearOrder R]

structure Prob (E : Events Ω) (R : Type*) [CommRing R] [LinearOrder R] where
  val : Set Ω → R
  empty : val ∅ = 0
  whole : val Set.univ = 1
  nonneg : ∀ A, E.ok A → 0 ≤ val A
  mono : ∀ A B, E.ok A → E.ok B → A ⊆ B → val A ≤ val B
  add : ∀ A B, E.ok A → E.ok B → (∀ o, o ∈ A → o ∉ B) → val (A ∪ B) = val A + val B

theorem Prob.fibers (μ : Prob E R) (f : Ω → X) (hf : ∀ i, E.ok {o | f o = i})
    (S : Finset X) : E.ok {o | f o ∈ S} ∧
      μ.val {o | f o ∈ S} = ∑ i ∈ S, μ.val {o | f o = i} := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [E.empty,μ.empty]
  | @insert i S hi ih =>
    have eq : {o | f o ∈ insert i S} = {o | f o = i} ∪ {o | f o ∈ S} := by ext; simp
    rw [eq]
    refine ⟨E.union _ _ (hf i) ih.1,?_⟩
    rw [μ.add _ _ (hf i) ih.1 (by
      intro o e h
      exact hi ((show f o = i from e) ▸ (show f o ∈ S from h))),ih.2,sum_insert hi]

variable [Fintype X]

noncomputable def candidates (A : X → Set Ω) (o : Ω) : Finset X := by
  classical
  exact univ.filter (fun x => o ∈ A x)

@[simp] theorem candidates_iff (A : X → Set Ω) (o : Ω) (x : X) :
    x ∈ candidates A o ↔ o ∈ A x := by
  classical
  simp [candidates]

theorem candidates_event (A : X → Set Ω) (h : ∀ x, E.ok (A x)) (B : Finset X) :
    E.ok {o | candidates A o = B} := by
  classical
  let D := fun x => if x ∈ B then A x else (A x)ᶜ
  have hd : ∀ x, E.ok (D x) := by
    intro x
    unfold D
    split
    · exact h x
    · exact E.compl _ (h x)
  have eq : {o | candidates A o = B} = {o | ∀ x ∈ univ, o ∈ D x} := by
    ext o
    simp only [Set.mem_ofPred_eq,mem_univ,forall_true_left]
    rw [Finset.ext_iff]
    apply forall_congr'
    intro x
    by_cases hx : x ∈ B <;> simp [D,hx]
  rw [eq]
  exact E.all _ _ hd

noncomputable def pick [Inhabited X] (B : Finset X) : X := by
  classical
  exact if h : B.Nonempty then h.choose else default

theorem pick_match [Inhabited X] (A : X → Set Ω) (o : Ω) (x : X) (hx : o ∈ A x) :
    o ∈ A (pick (candidates A o)) := by
  have h : (candidates A o).Nonempty := ⟨x,(candidates_iff _ _ _).mpr hx⟩
  apply (candidates_iff _ _ _).mp
  simpa only [pick,↓reduceDIte,h] using h.choose_spec

theorem pick_event [Inhabited X] (μ : Prob E R) (A : X → Set Ω)
    (h : ∀ x, E.ok (A x)) (i : X) : E.ok {o | pick (candidates A o) = i} := by
  classical
  have hm := (μ.fibers (candidates A) (candidates_event A h)
    (univ.filter fun B => pick B = i)).1
  simpa using hm

end PathDiscrepancy.Reconstruction
