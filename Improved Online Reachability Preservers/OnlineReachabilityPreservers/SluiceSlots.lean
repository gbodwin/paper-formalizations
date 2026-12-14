import OnlineReachabilityPreservers.SluiceHall

/-! Recover the selected incidences from the injection. Neither endpoint
uses more than its prescribed number of slots. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Sluice
open Finset
variable {V I E : Type*} [Fintype V] [Fintype E] [Fintype I] [DecidableEq V] [DecidableEq I]
  (v : E → V) (i : E → I) {b a H : ℕ}

def Within {U : Type*} [DecidableEq U] (u : E → U) (B : Finset E) (c : ℕ) : Prop :=
  ∀ x, (B.filter fun e => u e = x).card ≤ c

theorem select (cuts : Cuts v i b a H) :
    ∃ B : Finset E, H ≤ B.card ∧ Within v B b ∧ Within i B a := by
  classical
  let s := Fintype.card V*b-H
  have bound : H ≤ Fintype.card V*b := by simpa [across] using cuts ∅ ∅
  obtain ⟨f,inj,ok⟩ := (all_card_le_biUnion_card_iff_existsInjective' _).mp
    (hall v i cuts (s := s) rfl)
  have legal (x) : allowed v i x (f x) := (option ..).mp (ok x)
  let g := fun x : V × Fin b => f (.inl x)
  let B := (univ.image g).toLeft
  have used (e) : e ∈ B ↔ ∃ x, g x = Sum.inl e := by simp [B]
  refine ⟨B,?_,?_,?_⟩
  · let Y := B.disjSum ((univ : Finset (Fin s)).disjSum (∅ : Finset (I × Fin a)))
    have sub : univ.image g ⊆ Y := by
      intro y m
      rcases y with e|t|z
      · exact inl_mem_disjSum.mpr (mem_toLeft.mpr m)
      · exact inr_mem_disjSum.mpr (inl_mem_disjSum.mpr (mem_univ _))
      obtain ⟨x,_,eq⟩ := mem_image.mp m
      have hit := legal (.inl x)
      unfold g at eq
      rw [eq] at hit
      exact False.elim hit
    have one : Function.Injective g := fun _ _ eq => Sum.inl.inj (inj eq)
    have sz := card_le_card sub
    rw [card_image_of_injective _ one,card_univ,Fintype.card_prod,Fintype.card_fin] at sz
    simp only [Y,card_disjSum,card_univ,Fintype.card_fin,card_empty,add_zero,s] at sz
    omega
  · intro x
    let S := ({x} : Finset V) ×ˢ (univ : Finset (Fin b))
    have le : (B.filter fun e => v e = x).card ≤ (S.image g).card := by
      refine card_le_card_of_injOn Sum.inl ?_ (fun _ _ _ _ eq => Sum.inl.inj eq)
      intro e m
      obtain ⟨me,ex⟩ := mem_filter.mp m
      obtain ⟨z,eq⟩ := (used e).mp me
      have hit := legal (.inl z)
      change f (.inl z) = Sum.inl e at eq
      rw [eq] at hit
      exact mem_image.mpr ⟨z,mem_product.mpr ⟨mem_singleton.mpr
        ((show v e = z.1 from hit).symm.trans ex),mem_univ _⟩,eq⟩
    exact le.trans (card_image_le.trans (by simp [S]))
  intro y
  let S := ({y} : Finset I) ×ˢ (univ : Finset (Fin a))
  let Y := (∅ : Finset E).disjSum ((∅ : Finset (Fin s)).disjSum S)
  have le : (B.filter fun e => i e = y).card ≤ Y.card := by
    refine card_le_card_of_injOn (fun e => f (.inr e)) ?_
      (fun _ _ _ _ eq => Sum.inr.inj (inj eq))
    intro e m
    obtain ⟨me,ey⟩ := mem_filter.mp m
    obtain ⟨z,eq⟩ := (used e).mp me
    have hit := legal (.inr e)
    change f (.inr e) ∈ Y
    rcases h : f (.inr e) with d|t|x <;> rw [h] at hit
    · have ed : e = d := hit
      subst d
      exact False.elim (Sum.inl_ne_inr (inj (eq.trans h.symm)))
    · exact False.elim hit
    exact inr_mem_disjSum.mpr (inr_mem_disjSum.mpr (mem_product.mpr
      ⟨mem_singleton.mpr ((show i e = x.1 from hit).symm.trans ey),mem_univ _⟩))
  simpa [Y,S] using le

end OnlineReachabilityPreservers.Sluice
