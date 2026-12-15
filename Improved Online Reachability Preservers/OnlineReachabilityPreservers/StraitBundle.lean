import OnlineReachabilityPreservers.StraitJoin

/-! A packing is a finite set of distinct pairs of label supports. Each
pair witnesses a short chain, and no two chains use a common step label. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Separator
open Finset
variable {n p d r : ℕ} {E S T : Finset (Fin p × Fin n)}
  {F : Finset (Finset (Fin n) × Finset (Fin p))}

def Packed (E S T : Finset (Fin p × Fin n)) (d : ℕ)
    (F : Finset (Finset (Fin n) × Finset (Fin p))) : Prop :=
  (∀ f ∈ F, ∃ x ∈ S, ∃ y ∈ T, ∃ l ≤ d, Route E l x y f.1 f.2) ∧
    (F : Set (Finset (Fin n) × Finset (Fin p))).Pairwise (fun a b => Disjoint a.1 b.1 ∧ Disjoint a.2 b.2)

theorem Packed.size (h : Packed E S T d F) :
    (F.biUnion Prod.fst).card + (F.biUnion Prod.snd).card ≤ F.card * d := by
  calc
    _ ≤ (∑ f ∈ F, f.1.card) + ∑ f ∈ F, f.2.card := Nat.add_le_add card_biUnion_le card_biUnion_le
    _ = ∑ f ∈ F, (f.1.card + f.2.card) := (sum_add_distrib).symm
    _ ≤ ∑ _f ∈ F, d := by
      apply sum_le_sum
      intro f hf
      obtain ⟨_,_,_,_,_,le,route⟩ := h.1 f hf
      exact route.cost.trans le
    _ = _ := by simp

theorem Route.empty (x y : Fin p × Fin n) (h : Route E d x y ∅ ∅) : x = y := by
  generalize hv : (∅ : Finset (Fin n)) = V at h
  generalize hi : (∅ : Finset (Fin p)) = I at h
  induction h with
  | stay => rfl
  | vert => simp at hv
  | path => simp at hi
  | join _ _ a b =>
    obtain ⟨u,v⟩ := union_eq_empty.mp hv.symm
    obtain ⟨s,t⟩ := union_eq_empty.mp hi.symm
    exact (a u.symm s.symm).trans (b v.symm t.symm)
  | back _ a => exact (a hv hi).symm

theorem Packed.enlarge (h : Packed E S T d F) (apart : Disjoint S T)
    {x y : Fin p × Fin n} (hx : x ∈ S) (hy : y ∈ T)
    (chain : Avoid E (F.biUnion Prod.fst) (F.biUnion Prod.snd) d x y) :
    ∃ G, Packed E S T d G ∧ G.card = F.card+1 := by
  obtain ⟨l,V,J,u,le,v,i⟩ := chain
  let a := (V,J)
  have sep (b) (hb : b ∈ F) : Disjoint b.1 a.1 ∧ Disjoint b.2 a.2 :=
    ⟨v.mono_left (subset_biUnion_of_mem Prod.fst hb),i.mono_left (subset_biUnion_of_mem Prod.snd hb)⟩
  have fresh : a ∉ F := by
    intro old
    have vv : V = ∅ := disjoint_self.mp (sep a old).1
    have jj : J = ∅ := disjoint_self.mp (sep a old).2
    rw [vv,jj] at u
    exact disjoint_left.mp apart hx ((u.empty x y).symm ▸ hy)
  refine ⟨insert a F,⟨?_,?_⟩,card_insert_of_notMem fresh⟩
  · intro f hf
    rcases mem_insert.mp hf with rfl|old
    · exact ⟨x,hx,y,hy,l,le,u⟩
    exact h.1 _ old
  intro b hb c hc ne
  rcases mem_insert.mp hb with rfl|bold <;> rcases mem_insert.mp hc with rfl|cold
  · exact False.elim (ne rfl)
  · exact ⟨(sep _ cold).1.symm,(sep _ cold).2.symm⟩
  · exact sep _ bold
  exact h.2 bold cold ne

theorem pack (apart : Disjoint S T)
    (step : ∀ (X : Finset (Fin n)) (I : Finset (Fin p)), X.card + I.card ≤ r*d →
      ∃ x ∈ S, ∃ y ∈ T, Avoid E X I d x y) :
    ∃ F, Packed E S T d F ∧ F.card = r+1 := by
  have aux (i : ℕ) (hi : i ≤ r+1) : ∃ F, Packed E S T d F ∧ F.card = i := by
    induction i with
    | zero => exact ⟨∅,by simp [Packed],rfl⟩
    | succ i ih =>
      obtain ⟨F,h,sz⟩ := ih (by omega)
      have low := h.size.trans (Nat.mul_le_mul_right d (by omega : F.card ≤ r))
      obtain ⟨x,hx,y,hy,w⟩ := step _ _ low
      obtain ⟨G,g,more⟩ := h.enlarge apart hx hy w
      exact ⟨G,g,by omega⟩
  exact aux _ le_rfl

end OnlineReachabilityPreservers.Comparison.Separator
