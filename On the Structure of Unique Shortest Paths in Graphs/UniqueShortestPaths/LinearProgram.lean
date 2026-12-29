import UniqueShortestPaths.Flow

/-! Corollary 3.11, up to the separate LP uniqueness algorithm cited as [1].
Only positive-capacity arcs index variables. Each constraint uses an explicitly
linear left side, including conservation at coinciding terminals. -/
noncomputable section
namespace UniqueShortestPaths.LP
open scoped Classical
open Finset
variable {V I : Type*} {P : I → Path V}

abbrev Active (P : I → Path V) := ↥(used P)
abbrev Variables (P : I → Path V) := Active P × I
abbrev Constraints (P : I → Path V) := ((V × I) ⊕ Variables P) ⊕ Active P
abbrev Assignment (P : I → Path V) := Variables P → ℝ

def restrict (P : I → Path V) (G : I → Vector V) : Assignment P :=
  fun x => G x.2 x.1.val

def extend (P : I → Path V) (x : Assignment P) (i : I) : Vector V :=
  fun e => if h : e ∈ used P then x (⟨e,h⟩,i) else 0

def prescribed (P : I → Path V) : Assignment P := restrict P (multiflow P)

theorem restrict_extend (x : Assignment P) : restrict P (extend P x) = x := by
  funext a
  simp [restrict,extend,a.1.property]

theorem prescribe_extend (P : I → Path V) :
    extend P (prescribed P) = multiflow P := by
  funext i e
  by_cases he : e ∈ used P
  · simp [extend,he,prescribed,restrict]
  have hz : (P i).flow e = 0 :=
    le_antisymm (le_of_not_gt (fun h => he ⟨i,h⟩)) ((P i).nonneg e)
  simp [extend,he,multiflow,hz]

theorem ext_add (x y : Assignment P) (i : I) :
    extend P (x+y) i = extend P x i + extend P y i := by
  funext e
  by_cases h : e ∈ used P <;> simp [extend,h]

theorem ext_smul (a : ℝ) (x : Assignment P) (i : I) :
    extend P (a • x) i = a • extend P x i := by
  funext e
  by_cases h : e ∈ used P <;> simp [extend,h]

variable [Fintype V] [Fintype I]

def lhs (P : I → Path V) (c : Constraints P) : Assignment P →ₗ[ℝ] ℝ where
  toFun x := match c with
    | .inl (.inl (v,i)) => incidence (extend P x i) v
    | .inl (.inr a) => x a
    | .inr e => ∑ i, x (e,i)
  map_add' x y := by
    rcases c with ((⟨v,i⟩|a)|e) <;> simp [ext_add,sum_add_distrib]
  map_smul' a x := by
    rcases c with ((⟨v,i⟩|k)|e) <;> simp [ext_smul,mul_sum]

def Feasible (P : I → Path V) (x : Assignment P) := ∀ c : Constraints P,
  match c with
  | .inl (.inr _) => 0 ≤ lhs P c x
  | _ => lhs P c x = lhs P c (prescribed P)

theorem feasible_iff (x : Assignment P) :
    Feasible P x ↔ Rival (multiflow P) (extend P x) := by
  constructor
  · intro h
    refine ⟨fun i e => ?_,fun i => ?_,?_⟩
    · by_cases he : e ∈ used P
      · simp only [extend,dite_eq_left he,Pi.zero_apply]
        exact h (.inl (.inr (⟨e,he⟩,i)))
      · simp [extend,he]
    · funext v
      have he : incidence (extend P x i) v = incidence (extend P (prescribed P) i) v :=
        h (.inl (.inl (v,i)))
      rwa [prescribe_extend] at he
    · funext e
      rw [← prescribe_extend P,Finset.sum_apply,Finset.sum_apply]
      by_cases he : e ∈ used P
      · simp only [extend,dite_eq_left he]
        exact h (.inr ⟨e,he⟩)
      · simp [extend,he]
  · intro h c
    rcases c with ((⟨v,i⟩|⟨e,i⟩)|e)
    · change incidence (extend P x i) v = incidence (extend P (prescribed P) i) v
      rw [prescribe_extend,h.2.1 i]
    · have he := h.1 i e.val
      change 0 ≤ x (e,i)
      simpa [extend,e.property] using he
    · have he := congrFun h.2.2 e.val
      rw [← prescribe_extend P,Finset.sum_apply,Finset.sum_apply] at he
      change (∑ i, x (e,i)) = ∑ i, prescribed P (e,i)
      simpa [extend,e.property] using he

theorem known_feasible (P : I → Path V) : Feasible P (prescribed P) := by
  rw [feasible_iff,prescribe_extend]
  exact ⟨fun i => (P i).nonneg,fun _ => rfl,rfl⟩

theorem uniqueness_iff (P : I → Path V) :
    (∀ x, Feasible P x → x = prescribed P) ↔ Rigid (multiflow P) := by
  constructor
  · intro h G hG
    have he : extend P (restrict P G) = G := by
      funext i e
      by_cases he : e ∈ used P
      · simp [extend,he,restrict]
      have hz : G i e = 0 :=
        le_antisymm (le_of_not_gt fun hg => he (hG.support i e hg)) (hG.1 i e)
      simp [extend,he,hz]
    have hf := h (restrict P G) ((feasible_iff _).mpr (by rw [he];exact hG))
    rw [← he,hf,prescribe_extend]
  · intro h x hx
    rw [← restrict_extend x,h _ ((feasible_iff x).mp hx)]
    rfl

theorem reduction (P : I → Path V) (hs : ∀ i, (P i).Simple)
    (hk : 2 ≤ Fintype.card I) :
    Strong P ↔ ∃! x, Feasible P x := by
  rw [theorem_3_5 _ hs hk,← uniqueness_iff]
  constructor
  · exact fun h => ⟨_,known_feasible P,h⟩
  · rintro ⟨x,_,hx⟩ y hy
    exact (hx y hy).trans (hx _ (known_feasible P)).symm

theorem dimensions (P : I → Path V) :
    Fintype.card (Variables P) = Fintype.card (Active P) * Fintype.card I ∧
    Fintype.card (Constraints P) = Fintype.card V * Fintype.card I +
      Fintype.card (Active P) * Fintype.card I + Fintype.card (Active P) := by
  simp [Variables, Constraints]

end UniqueShortestPaths.LP
