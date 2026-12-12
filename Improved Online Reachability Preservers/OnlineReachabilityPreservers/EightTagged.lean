import OnlineReachabilityPreservers.EightNested
import OnlineReachabilityPreservers.HalfSixAlignedScores
import OnlineReachabilityPreservers.MixedBlockPacking

/-! Disjoint nested return supports after grouping by landing scores. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.EightGroup
open Finset MixedBlock
local notation "Before" => SourceAudit.BeforeIn
variable {n p L : ℕ} {rows : Fin p → List (Fin n)} {f : Fin p → Fin n → ℕ}

abbrev Tags (rows : Fin p → List (Fin n)) (L : ℕ) :=
  (i : Fin p) → Fin n → Fin (2*((rows i).length/L)+1)

structure Grouped (rows : Fin p → List (Fin n)) (L : ℕ) (f : Fin p → Fin n → ℕ)
    (S : Fin p → Finset (Fin n)) (tag : Tags rows L) : Prop where
  inside : ∀ i, S i ⊆ (rows i).toFinset
  load : ∀ i k, ((S i).filter fun x => tag i x = k).card ≤ L
  same : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, tag i x = tag i y → f i x/L = f i y/L
  force : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, (rows i).idxOf x/L = f i y/L → tag i x = tag i y

theorem group_exists (nd : ∀ i, (rows i).Nodup) (ranked : EightRanked rows f)
    (pos : 0 < L) :
    ∃ S tag, Grouped rows L f S tag ∧ (∑ i, (rows i).length) ≤ 5*∑ i, (S i).card := by
  let score (i) (x) : Fin ((rows i).length/L+1) :=
    ⟨min (f i x) (rows i).length / L, Nat.lt_succ_of_le (Nat.div_le_div_right (min_le_right ..))⟩
  have eq (i x) (h : x ∈ (rows i).toFinset) : (score i x).val = f i x/L := by
    have b := (ranked.1 i x (List.mem_toFinset.mp h)).trans List.idxOf_le_length
    simp [score,min_eq_left b]
  choose S sub mass tag load same force using fun i =>
    exists_row_score_tags (rows i) (nd i) pos (rows i).toFinset Subset.rfl (score i)
  refine ⟨S,tag,⟨sub,load,?_,?_⟩,?_⟩
  · intro i x hx y hy h
    rw [← eq i x (sub i hx),← eq i y (sub i hy),same i x hx y hy h]
  · intro i x hx y hy h
    exact force i x hx y hy (by rw [eq i y (sub i hy),h])
  · rw [mul_sum]
    exact sum_le_sum fun i _ => by simpa only [List.toFinset_card_of_nodup (nd i)] using mass i

variable {S T : Fin p → Finset (Fin n)} {tag : Tags rows L}

def Nest (rows : Fin p → List (Fin n)) (L : ℕ) (S : Fin p → Finset (Fin n))
    (tag : Tags rows L) (e : Finset (Fin p × Fin n)) : Prop :=
  e ⊆ cells S ∧ ∃ i s t u v, e = {(i,s),(i,t),(i,u),(i,v)} ∧
    tag i s = tag i t ∧ tag i u = tag i v ∧ tag i s ≠ tag i u ∧
    Before rows i u s ∧ Before rows i s t ∧ Before rows i t v ∧
    (∃ A B C, EightReturn rows i s u A B C) ∧ (∃ A B C, EightReturn rows i v t A B C)

theorem Nest.size {e} (h : Nest rows L S tag e) : e.card = 4 := by
  obtain ⟨_,i,s,t,u,v,rfl,a,b,c,us,st,tv,_⟩ := h
  have su : s ≠ u := fun e => c (e ▸ rfl)
  have sv : s ≠ v := fun e => c ((congrArg (tag i) e).trans b.symm)
  have tu : t ≠ u := fun e => c (a.trans (congrArg (tag i) e))
  have uv : u ≠ v := by intro e; subst v; exact (us.2.2.trans (st.2.2.trans tv.2.2)).false
  simp [card_insert_of_notMem,su,sv,tu,uv,listBefore_ne st,listBefore_ne tv]

theorem pack_or_erase (rows : Fin p → List (Fin n)) (L : ℕ)
    (S : Fin p → Finset (Fin n)) (tag : Tags rows L) :
    ∃ B : Finset (Finset (Fin p × Fin n)), (∀ e ∈ B, Nest rows L S tag e) ∧
      (B : Set (Finset (Fin p × Fin n))).PairwiseDisjoint id ∧
      ∃ T : Fin p → Finset (Fin n), (∀ i, T i ⊆ S i) ∧ (∀ e, ¬ Nest rows L T tag e) ∧
        (∑ i, (S i).card) ≤ 4*B.card + ∑ i, (T i).card := by
  classical
  let F := univ.filter (Nest rows L S tag)
  have spec : ∀ e ∈ F, Nest rows L S tag e := fun _ h => (mem_filter.mp h).2
  obtain ⟨B,sub,disj,_,hit,cost⟩ := exists_maximum_disjoint_pattern_packing F 4
    (fun e he => card_pos.mp (by rw [(spec e he).size]; decide)) (fun e he => (spec e he).size.le)
  let D := B.biUnion id
  let T (i) := (S i).filter fun x => (i,x) ∉ D
  have inside (i) : T i ⊆ S i := filter_subset ..
  refine ⟨B,fun e he => spec e (sub he),disj,T,inside,?_,?_⟩
  · rintro e ⟨inc,pat⟩
    have all : e ⊆ cells S := by
      rintro ⟨i,x⟩ h
      exact cell_mem.mpr (inside i (cell_mem.mp (inc h)))
    obtain ⟨⟨i,x⟩,hx⟩ := hit e (mem_filter.mpr ⟨mem_univ _,all,pat⟩)
    exact (mem_filter.mp (cell_mem.mp (inc (mem_inter.mp hx).1))).2 (mem_inter.mp hx).2
  have cover : cells S ⊆ D ∪ cells T := by
    rintro ⟨i,x⟩ h
    by_cases present : (i,x) ∈ D
    · exact mem_union_left _ present
    exact mem_union_right _ (cell_mem.mpr (mem_filter.mpr ⟨cell_mem.mp h,present⟩))
  rw [← cell_count,← cell_count]
  exact (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_right cost _))

end OnlineReachabilityPreservers.EightGroup
