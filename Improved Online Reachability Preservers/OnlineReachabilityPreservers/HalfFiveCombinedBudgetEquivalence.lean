import OnlineReachabilityPreservers.HalfFiveMaximalOppositeMarks

/-! Compare the combined omission budget with a single sublist repair. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset SimpleGraph
open scoped Classical

local notation "Before" => SourceAudit.BeforeIn

variable {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}

omit [Fintype V] in
/-- When each incidence has at most one opposite partner, all incidences
can be protected. An isolated incidence receives its own row label. -/
theorem exists_fully_marked_of_uniqueOppositePartners {rows : Fin p → List V}
    (unique : UniqueOppositePartnersAtVertices rows) :
    ∃ marks : Fin p → V → Option (Fin p), MarkedOppositeCohorts rows marks ∧
      ∀ i x, marks i x ≠ none := by
  let marks (i : Fin p) (x : V) : Option (Fin p) :=
    if h : ∃ j, OppositeAtVertex rows x i j then some (Classical.choose h) else some i
  have eq {i j x} (h : OppositeAtVertex rows x i j) : marks i x = some j := by
    have found : ∃ k, OppositeAtVertex rows x i k := ⟨j,h⟩
    dsimp only [marks]
    rw [dite_eq_left found,unique (Classical.choose_spec found) h]
  refine ⟨marks,fun i j x y f b => Or.inr ⟨eq ⟨y,Or.inl ⟨f,b⟩⟩,
      eq ⟨x,Or.inr ⟨b,f⟩⟩,eq ⟨y,Or.inr ⟨f,b⟩⟩,eq ⟨x,Or.inl ⟨b,f⟩⟩⟩,?_⟩
  intro i x
  simp only [marks]
  split <;> simp

omit [Fintype V] in
/-- Full protection counts every cell of a simple row family. -/
theorem protectedIncidenceCount_eq_mass_of_fully_marked {rows : Fin p → List V}
    {marks : Fin p → V → Option (Fin p)} (simple : ∀ i, (rows i).Nodup)
    (marked : ∀ i x, x ∈ rows i → marks i x ≠ none) :
    protectedIncidenceCount rows marks = ∑ i, (rows i).length := by
  apply sum_congr rfl
  intro i _
  rw [filter_true_of_mem (fun x on => marked i x (List.mem_toFinset.mp on)),List.toFinset_card_of_nodup (simple i)]

/-- If one may first choose arbitrary ordered sublists, the combined
marking and omission budget is equivalent to retaining at least 119/200
of the original mass with at most one opposite partner per incidence. -/
theorem exists_combined_omission_budget_iff_partner_repair (rows : Fin p → List V)
    (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 4) :
    let M := ∑ i, (rows i).length
    (∃ restricted : Fin p → List V, (∀ i, (restricted i).Sublist (rows i)) ∧
      ∃ marks : Fin p → V → Option (Fin p), MarkedOppositeCohorts restricted marks ∧
        ∃ omitted : Finset (residualIncidenceGraph restricted marks).ConnectedComponent,
          (∀ c ∉ omitted, hasLocalResidualMask c) ∧
          120 * ((M - ∑ i, (restricted i).length) + ∑ c ∈ omitted, phaseComponentSize c) ≤
            M + 80 * protectedIncidenceCount restricted marks) ↔
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      UniqueOppositePartnersAtVertices kept ∧ 119 * M ≤ 200 * ∑ i, (kept i).length := by
  dsimp only
  let M := ∑ i, (rows i).length
  constructor
  · rintro ⟨restricted,sub,marks,matched,omitted,shape,cost⟩
    have restrictedSimple (i : Fin p) := (sub i).nodup (simple i)
    have restrictedFree : HalfBridgeFree (Before restricted) 4 :=
      localOrderAdmissible_of_sublist (half := true) simple sub free
    obtain ⟨kept,keptSub,_,unique,mass⟩ := exists_local_opposite_partner_sublists_with_omitted_components
      restricted restrictedSimple restrictedFree marks matched omitted shape
    refine ⟨kept,fun i => (keptSub i).trans (sub i),unique,?_⟩
    have restrictedLe : (∑ i, (restricted i).length) ≤ M := sum_le_sum fun i _ => (sub i).length_le
    omega
  · rintro ⟨kept,sub,unique,mass⟩
    obtain ⟨marks,matched,fullyMarked⟩ := exists_fully_marked_of_uniqueOppositePartners unique
    have protectedMass := protectedIncidenceCount_eq_mass_of_fully_marked
      (fun i => (sub i).nodup (simple i)) (fun i x _ => fullyMarked i x)
    have empty (v : ResidualRowIncidence kept marks) : False := fullyMarked _ _ v.property.2
    refine ⟨kept,sub,marks,matched,∅,fun _ _ => Or.inr (Or.inr fun v _ => (empty v).elim),?_⟩
    simp only [sum_empty,add_zero,protectedMass]
    have keptLe : (∑ i, (kept i).length) ≤ M := sum_le_sum fun i _ => (sub i).length_le
    omega

end OnlineReachabilityPreservers
