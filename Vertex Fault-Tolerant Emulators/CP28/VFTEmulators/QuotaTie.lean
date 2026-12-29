import VFTEmulators.Gaps
namespace VFTEmulators.Inter
open Finset Live
open scoped Classical
noncomputable section
variable {V B : Type} {S : Graph V} {k : ℕ}
  (D : View B S k) {u j : ℕ} {p l r : Word B} {e : Sym2 B} {a : Tag S k}
variable [DecidableEq V] [DecidableEq B] [Fintype B]
  {K : Word B → Prop} {uv : V × V} {s : Finset (Tag S k)} {f R L : ℕ}
local notation "A" => scale k R L


theorem singletons (small : j ≤ 1) : (group D K u j uv ∅).card ≤ 1 := by
  apply card_le_one.mpr
  intro p hp q hq
  obtain ⟨l,g,t,_⟩ := (group_iff D).mp hp
  obtain ⟨m,h,r,_⟩ := (group_iff D).mp hq
  by_cases pos : j = 1
  · obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (l.trans pos)
    obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp (m.trans pos)
    have ha := (info D g).2.2.1 a (by simp)
    have hb := (info D h).2.2.1 b (by simp)
    obtain ⟨v,w⟩ := uv
    rw [D.unique ha hb ((ends_one t).trans (ends_one r).symm)]
  have z : j = 0 := by omega
  rw [List.length_eq_zero_iff.mp (l.trans z),List.length_eq_zero_iff.mp (m.trans z)]

omit [DecidableEq V] in
theorem massPos (pk : 0 < k) (pr : 0 < R) (pl : 0 < L) (hf : 0 < f)
    (a : Tag S k) : 8*k ≤ density f R L {a} := by
  simp only [density,card_singleton,pow_one,prod_singleton,Record.cost,Record.rate]
  exact Nat.le_mul_of_pos_right _ (by split <;> positivity)

theorem ties (ih : ∀ i < j, Bound D K f R L i)
    (pk : 0 < k) (pr : 0 < R) (pl : 0 < L) (hf : 0 < f)
    (eg : e ∈ D.G) :
    ((group D K u j uv ∅).filter fun p => e ∈ p).card ≤ Q A f u j := by
  let label := fun i : Fin k => ((i,⟨_,D.inc e eg⟩,role i.val) : Tag S k)
  let sets := fun i => group D K u j uv {label i}
  have per (i : Fin k) : 8*k*(sets i).card ≤ 2*Q A f u j :=
    (Nat.mul_le_mul_right _ (massPos pk pr pl hf _)).trans
      (fixedGap D ih (singleton_nonempty _))
  have sub : ((group D K u j uv ∅).filter fun p => e ∈ p) ⊆ univ.biUnion sets := by
    intro p hp
    obtain ⟨m,he⟩ := mem_filter.mp hp
    obtain ⟨l,r,rfl⟩ := List.append_of_mem he
    obtain ⟨len,h,t,_⟩ := (group_iff D).mp m
    obtain ⟨a,ha,pos,_⟩ := labelAt D h
    exact mem_biUnion.mpr ⟨a.1,mem_univ _,(group_iff D).mpr ⟨len,h,t,
      singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,l,e,r,rfl,eg,rfl,pos,rfl⟩)⟩⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 8*k by positivity)
  refine (Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)).trans ?_
  rw [mul_sum]
  have z := sum_le_sum (s := univ) (fun i _ => per i)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at z
  exact z.trans (by nlinarith [Nat.zero_le (k*Q A f u j)])

theorem spreadOf (ih : ∀ i < j, Bound D K f R L i)
    {T : Finset (Word B)} (sub : T ⊆ group D K u j uv ∅)
    (big : Q A f u j ≤ T.card) :
    Record.Spread (Record.cost f R L) (8*k) T (marks D u) := by
  intro p _ s _
  by_cases ne : s.Nonempty
  · have inc : (T.filter fun q => s ⊆ marks D u q) ⊆ group D K u j uv s := by
      intro q hq
      obtain ⟨m,h⟩ := mem_filter.mp hq
      obtain ⟨len,g,t,_⟩ := (group_iff D).mp (sub m)
      exact (group_iff D).mpr ⟨len,g,t,h⟩
    exact (Nat.mul_le_mul_left _ (card_le_card inc)).trans
      ((fixedGap D ih ne).trans (Nat.mul_le_mul_left 2 big))
  simp [not_nonempty_iff_eq_empty.mp ne]; omega
end
end VFTEmulators.Inter
