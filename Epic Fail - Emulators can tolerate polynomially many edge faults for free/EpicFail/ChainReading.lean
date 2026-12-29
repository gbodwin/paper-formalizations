import EpicFail.Boundary
namespace EpicFail.ChainReading
open EpicFail.Odd

def Blocked {V : Type*} (B : Blocks V) (x : V) (l : List V) :=
  ∃ e ∈ edges x l, ∃ a ∈ edges x l, (e,a) ∈ B

/-- In the oriented-path definition, the later edge of any blocked pair
has a vertex strictly following the earlier edge. -/
theorem oriented {V : Type*} [DecidableEq V] {H : Edges V} {r : Sym2 V → ℕ}
    {k : ℕ} {B : Blocks V} (valid : Double H r k B) (x : V) (l : List V)
    (h : chain B x l) : ¬ Blocked B x l := by
  rintro ⟨e,he,a,ha,hb⟩
  have no : ∀ e, (e,e) ∉ B := fun a hm =>
    (lt_irrefl (r a)) (Finset.mem_filter.mp (valid.1 (a,a) hm).2).2
  exact chain_free no h he ha hb

abbrev V := Fin 4
def H : Edges V := {s(0,1),s(1,2),s(2,3)}
def B : Blocks V := {(s(0,1),s(2,3))}
def ρ (e : Sym2 V) := if e = s(1,2) then 2 else if e = s(0,1) then 1 else 0

theorem valid : Double H ρ 3 B := by
  constructor
  · intro p hp
    rw [B,Finset.mem_singleton] at hp
    subst p
    decide
  · intro C sub cy
    have eq : C = H := Finset.eq_of_subset_of_card_le sub
      ((by decide : H.card ≤ 3).trans cy.min_size)
    rw [eq] at cy
    obtain ⟨l,h⟩ := Search.opens (P := ({s(1,2),s(2,3)} : Edges V))
      (x := 0) (v := 1) cy (by decide)
    cases l with
    | nil => exact (show (0:V) ≠ 1 by decide) h.finish |>.elim
    | cons y l =>
      have bad : ∀ a : V, s(0,a) ∉ ({s(1,2),s(2,3)} : Edges V) := by decide
      exact (bad y (h.inc _ (by simp [edges]))).elim

theorem ordered : Set.InjOn ρ (H : Set _) := by
  intro a ha b hb
  change a ∈ H at ha
  change b ∈ H at hb
  simp only [H,Finset.mem_insert,Finset.mem_singleton] at ha hb
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;> decide

theorem forbidden_iff (x : V) (e : Sym2 V) :
    x ∈ forbidden B e ↔ (e = s(0,1) ∧ x ∈ s(2,3)) ∨ (e = s(2,3) ∧ x ∈ s(0,1)) := by
  simp only [forbidden,Finset.mem_biUnion,in_partners,B,Finset.mem_singleton,Prod.mk.injEq,
    Sym2.mem_toFinset]
  grind

/-- Definition 6 actually tests two chains going out from the middle.
A block can straddle the two arms. -/
theorem outward_blocked : SCUM H ρ B 1 1 2 [0] [3] ∧ Blocked B 0 [1,2,3] := by
  refine ⟨⟨rfl,rfl,by decide,by decide,?_,?_⟩,?_⟩
  · intro e he
    simp only [edges,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl <;> decide
  · simp only [chain,List.mem_singleton,forall_eq,forbidden_iff,List.not_mem_nil,
      false_implies,implies_true,and_true]
    decide
  · exact ⟨s(0,1),by decide,s(2,3),by decide,by decide⟩

/-- On the shorter segment the block's other edge is absent, but its
endpoint is still forbidden. -/
theorem unblocked_not_chain :
    Search.Path H 0 2 [1,2] ∧ ¬ Blocked B 0 [1,2] ∧ ¬ chain B 0 [1,2] := by
  refine ⟨⟨?_,rfl,by decide⟩,?_,?_⟩
  · intro e he
    simp [edges] at he
    rcases he with rfl|rfl <;> decide
  · rintro ⟨e,he,a,ha,hb⟩
    rw [B,Finset.mem_singleton,Prod.mk.injEq] at hb
    rw [hb.2] at ha
    exact (by decide : s(2,3) ∉ edges (0:V) [1,2]) ha
  · intro h
    rw [chain] at h
    exact h.1 2 (by simp) ((forbidden_iff _ _).mpr (.inl ⟨rfl,by decide⟩))

end EpicFail.ChainReading
