import OnlineReachabilityPreservers.ReturnTrace

/-! A maximal collection with disjoint incidence supports and disjoint
sets of possible return landings gives a bound on both deletion and vertex costs. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Interior
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] [Fintype V] {p h T : ℕ} {rows : Fin p → List V}

def Packing (rows : Fin p → List V) (h T : ℕ) (B : Finset (Pattern p V)) : Prop :=
  (∀ e ∈ B, SparseCycle rows h T e) ∧
  ∀ e ∈ B, ∀ f ∈ B, e ≠ f → Disjoint e.1 f.1 ∧ Disjoint e.2 f.2

theorem pack (rows : Fin p → List V) (h T : ℕ) :
    ∃ B : Finset (Pattern p V), Packing rows h T B ∧
      ∀ e, SparseCycle rows h T e → Disjoint e.1 (B.biUnion Prod.fst) →
        (e.2 ∩ B.biUnion Prod.snd).Nonempty := by
  let F := univ.filter (Packing rows h T)
  have eligible (B) : B ∈ F ↔ Packing rows h T B := by simp [F]
  have empty : ∅ ∈ F := (eligible _).mpr (by simp [Packing])
  obtain ⟨B,mem,best⟩ := exists_max_image F card ⟨∅,empty⟩
  have blk := (eligible _).mp mem
  refine ⟨B,blk,?_⟩
  intro e hcycle disj
  by_contra no
  have sep (f) (hf : f ∈ B) : Disjoint e.1 f.1 ∧ Disjoint e.2 f.2 := by
    refine ⟨disjoint_left.mpr fun x u v =>
      disjoint_left.mp disj u (mem_biUnion.mpr ⟨f,hf,v⟩),?_⟩
    exact disjoint_left.mpr fun x u v =>
      no ⟨x,mem_inter.mpr ⟨u,mem_biUnion.mpr ⟨f,hf,v⟩⟩⟩
  have fresh : e ∉ B := by
    intro m
    obtain ⟨_,_,_,x,_,_,_,on,_⟩ := hcycle
    exact disjoint_left.mp (sep e m).2 on on
  have more : Packing rows h T (insert e B) := by
    constructor
    · intro f hf
      rcases mem_insert.mp hf with rfl|m
      · exact hcycle
      exact blk.1 f m
    intro f hf g hg ne
    rcases mem_insert.mp hf with rfl|m <;> rcases mem_insert.mp hg with rfl|l
    · exact (ne rfl).elim
    · exact sep _ l
    · exact ⟨(sep _ m).1.symm,(sep _ m).2.symm⟩
    exact blk.2 _ m _ l ne
  have := best _ ((eligible _).mpr more)
  rw [card_insert_of_notMem fresh] at this
  omega

theorem packing_cover (ss : ∀ i, (rows i).Nodup) (h T : ℕ) :
    ∃ B : Finset (Pattern p V), Packing rows h T B ∧
      ∃ E : Finset (Fin p × V), ∃ X : Finset V,
      E.card ≤ B.card * (2*(h+1)) ∧ X.card ≤ B.card * (T-1) ∧
      ∀ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) →
        (∀ i v, v ∈ kept i → (i,v) ∉ E) → ∀ t, (land kept h t).Nonempty →
        T ≤ (land rows h t).card ∨ (land rows h t ∩ X).Nonempty := by
  obtain ⟨B,blk,hit⟩ := pack rows h T
  refine ⟨B,blk,B.biUnion Prod.fst,B.biUnion Prod.snd,?_,?_,?_⟩
  · exact card_biUnion_le.trans ((sum_le_sum fun e m => (blk.1 e m).1).trans (by simp))
  · exact card_biUnion_le.trans ((sum_le_sum (g := fun _ => T-1) fun e m =>
      Nat.le_sub_one_of_lt (blk.1 e m).2.1).trans (by simp))
  intro kept sub avoid t active
  rcases le_or_gt T (land rows h t).card with many|few
  · exact .inl many
  obtain ⟨A,cycle,miss⟩ := trace_cycle ss sub avoid t active few
  exact .inr (hit (A,land rows h t) cycle miss)

end OnlineReachabilityPreservers.Detour.Interior
