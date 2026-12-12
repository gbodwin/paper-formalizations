import OnlineReachabilityPreservers.SpanChoice

/-! Reserve two disjoint routes when a minimal crossing survives. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Span
open Finset Detour
variable {n p W g : ℕ} {rows : Fin p → List (Fin n)} {T U : Fin p → Finset (Fin n)}

theorem ActiveCross.mono {i x d} (h : ActiveCross rows W T i x d) (sub : ∀ j, T j ⊆ U j) :
    ActiveCross rows W U i x d := by
  obtain ⟨y,a,r,nd,off,len,on,lt,live⟩ := h
  exact ⟨y,a,r,nd,off,len,on,lt,fun j m => (live j m).mono (sub j)⟩

theorem Double.supply (h : Double rows W g T) : Supply rows W (g+1) T := by
  obtain ⟨U,sub,base,_⟩ := h
  intro i x hx d le cross R t ht
  obtain ⟨y,a,r,nd,off,len,on,lt,dead⟩ := base i x (sub i hx) d le cross R t (sub R ht)
  refine ⟨y,a,r,nd,off,len,on,lt,fun j m => ?_⟩
  exact subset_empty.mp ((sub j).trans_eq (dead j m))

theorem Double.basic (h : Double rows W g T) : Supply rows W g T :=
  fun i x hx d le => h.supply i x hx d (by omega)

theorem reserve (base : Supply rows W (g+1) U) :
    ∃ T, (∀ i, T i ⊆ U i) ∧ (∑ i, (U i).card) ≤ 8*(g+3)*∑ i, (T i).card ∧
      Double rows W g T := by
  classical
  let A i := (U i).filter fun x => ActiveCross rows W U i x (g+3)
  let B i := U i \ A i
  have sub (i) : A i ⊆ U i := filter_subset ..
  have tally : (∑ i, (B i).card) + (∑ i, (A i).card) = ∑ i, (U i).card := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => card_sdiff_add_card_eq_card (sub i)
  by_cases few : (∑ i, (A i).card) ≤ ∑ i, (B i).card
  · have incl (i) : B i ⊆ U i := sdiff_subset
    refine ⟨B,incl,?_,U,incl,base,?_⟩
    · have h : (∑ i, (U i).card) ≤ 2*∑ i, (B i).card := by omega
      exact h.trans (Nat.mul_le_mul_right _ (by omega))
    intro i x hx active
    obtain ⟨on,miss⟩ := mem_sdiff.mp hx
    exact (miss (mem_filter.mpr ⟨on,active.mono incl⟩)).elim
  have take (i) (x : Fin n) : ∃ (y : Fin n) (a : List (Fin p)), i ∉ a ∧ a.length ≤ g+3 ∧
      (x ∈ A i → Route rows x y a ∧ a.Nodup ∧ y ∈ rows i ∧
        block rows W i y < block rows W i x ∧ ∀ j ∈ a, (U j).Nonempty) := by
    by_cases hx : x ∈ A i
    · obtain ⟨y,a,r,nd,off,len,on,lt,live⟩ := (mem_filter.mp hx).2
      exact ⟨y,a,off,len,fun _ => ⟨r,nd,on,lt,live⟩⟩
    exact ⟨x,[],by simp,by simp,fun h => (hx h).elim⟩
  choose y a spec using take
  let bad (e : Fin p × Fin n) := (a e.1 e.2).toFinset
  obtain ⟨kept,inside,mass,cut⟩ := cut_incidence Prod.fst (fun i => (A i).nodup_toList)
    (by omega : 0 < g+3) bad (fun e m => (spec e.1 e.2).1 (List.mem_toFinset.mp m))
    (fun e => (List.toFinset_card_le _).trans (spec e.1 e.2).2.1)
  let T i := (kept i).toFinset
  have here (i) {x} (hx : x ∈ T i) : x ∈ A i :=
    mem_toList.mp ((inside i).subset (List.mem_toFinset.mp hx))
  have incl (i) : T i ⊆ U i := fun _ h => sub i (here i h)
  refine ⟨T,incl,?_,U,incl,base,?_⟩
  · simp only [length_toList] at mass
    simp only [T,List.toFinset_card_of_nodup ((inside _).nodup (nodup_toList _))]
    rw [show 8*(g+3) = 2*(4*(g+3)) by omega,mul_assoc 2]
    omega
  intro _ _ _ _ i x hx
  obtain ⟨path,nd,on,lt,live⟩ := (spec i x).2.2 (here i hx)
  refine ⟨_,_,path,nd,(spec i x).1,(spec i x).2.1,on,lt,fun j m => ⟨live j m,?_⟩⟩
  exact eq_empty_iff_forall_notMem.mpr fun z hz => cut i x (List.mem_toFinset.mp hx) j z
    (List.mem_toFinset.mp hz) (List.mem_toFinset.mpr m)

end OnlineReachabilityPreservers.Span
