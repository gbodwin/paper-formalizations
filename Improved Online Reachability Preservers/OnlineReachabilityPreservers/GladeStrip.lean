import OnlineReachabilityPreservers.GladeStar

/-! Strip a minimum-rank vertex. If it is a leaf, strip its neighbor too. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Glade
open Finset
variable {V : Type*} [Fintype V] [LinearOrder V] {rank : V → ℕ}
  {F : Finset (V × V)} {A : Finset V}

theorem strip (inc : ∀ e ∈ F, rank e.1 < rank e.2)
    (ends : ∀ e ∈ F, e.1 ∈ A ∧ e.2 ∈ A) (nonempty : A.Nonempty) :
    ∃ B ⊂ A, ∃ H ⊆ F, Pays H (3*(A.card-B.card)+7*H.card) ∧
      ∀ e ∈ F \ H, e.1 ∈ B ∧ e.2 ∈ B := by
  classical
  obtain ⟨x,mx,low⟩ := exists_min_image A rank nonempty
  have off (e) (m : e ∈ F) : e.2 ≠ x := by
    intro eq
    have lt := inc e m
    rw [eq] at lt
    exact lt.not_ge (low _ (ends e m).1)
  let G := F.filter fun e => e.1 = x
  by_cases one : G.card = 1
  · obtain ⟨⟨a,y⟩,eq⟩ := card_eq_one.mp one
    have on : (a,y) ∈ G := by rw [eq]; simp
    obtain ⟨m,ax⟩ := mem_filter.mp on
    change a = x at ax
    subst a
    have my : y ∈ A.erase x := mem_erase.mpr ⟨off _ m,(ends _ m).2⟩
    let H := F.filter fun e => e.1 = y ∨ e.2 = y
    have sub : H ⊆ F := filter_subset _ _
    refine ⟨(A.erase x).erase y,(erase_subset _ _).trans_ssubset (erase_ssubset mx),H,sub,?_,?_⟩
    · have c := card_erase_add_one mx
      have d := card_erase_add_one my
      rw [show A.card - ((A.erase x).erase y).card = 2 by omega]
      exact leaf (fun e h => inc e (sub h)) (fun _ h => (mem_filter.mp h).2)
        (show (x,y) ∈ H from mem_filter.mpr ⟨m,.inr rfl⟩)
    intro e he
    obtain ⟨inF,out⟩ := mem_sdiff.mp he
    have avoid : e.1 ≠ y ∧ e.2 ≠ y := not_or.mp (fun h => out (mem_filter.mpr ⟨inF,h⟩))
    have no : e.1 ≠ x := by
      intro hit
      have mem : e ∈ G := mem_filter.mpr ⟨inF,hit⟩
      rw [eq,mem_singleton] at mem
      exact avoid.2 (congrArg Prod.snd mem)
    exact ⟨mem_erase.mpr ⟨avoid.1,mem_erase.mpr ⟨no,(ends _ inF).1⟩⟩,
      mem_erase.mpr ⟨avoid.2,mem_erase.mpr ⟨off _ inF,(ends _ inF).2⟩⟩⟩
  have sub : G ⊆ F := filter_subset _ _
  refine ⟨A.erase x,erase_ssubset mx,G,sub,?_,?_⟩
  · have c := card_erase_add_one mx
    rw [show A.card - (A.erase x).card = 1 by omega]
    exact root (x := x) (fun e h => inc e (sub h)) (fun _ h => (mem_filter.mp h).2) one
  intro e he
  obtain ⟨inF,out⟩ := mem_sdiff.mp he
  exact ⟨mem_erase.mpr ⟨fun h => out (mem_filter.mpr ⟨inF,h⟩),(ends _ inF).1⟩,
    mem_erase.mpr ⟨off _ inF,(ends _ inF).2⟩⟩

theorem bound (inc : ∀ e ∈ F, rank e.1 < rank e.2) (ends : ∀ e ∈ F, e.1 ∈ A ∧ e.2 ∈ A) :
    Pays F (3*A.card + 7*F.card) := by
  classical
  induction A using Finset.strongInductionOn generalizing F with
  | _ A ih =>
    by_cases nonempty : A.Nonempty
    · obtain ⟨B,smaller,H,sub,paid,left⟩ := strip inc ends nonempty
      have rest := ih B smaller (fun e m => inc e (mem_sdiff.mp m).1) left
      refine paid.join rest (fun e m => ?_) ?_
      · by_cases u : e ∈ H
        · exact mem_union_left _ u
        exact mem_union_right _ (mem_sdiff.mpr ⟨m,u⟩)
      rw [card_sdiff_of_subset sub]
      have := card_le_card sub
      have := card_lt_card smaller
      omega
    have zero : F = ∅ := eq_empty_iff_forall_notMem.mpr fun e m => nonempty ⟨_,(ends e m).1⟩
    rw [zero]
    exact empty

end OnlineReachabilityPreservers.Detour.Glade
