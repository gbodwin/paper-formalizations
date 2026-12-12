import OnlineReachabilityPreservers.SpanInside

/-! Reserve a shortest return up to 2g+7 steps and select a common length class. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Span
open Finset Detour
variable {n p W : ℕ} {rows : Fin p → List (Fin n)}

theorem shortest (rows : Fin p → List (Fin n)) (W g : ℕ) (i : Fin p) (x : Fin n) :
    ∃ (q : Fin (2*g+9)) (y : Fin n) (a : List (Fin p)), i ∉ a ∧ a.length ≤ 2*g+7 ∧
      (∀ d ≤ 2*g+7, Cross rows W i x d → q.val ≤ d) ∧
      (q.val ≤ 2*g+7 → Route rows x y a ∧ a.Nodup ∧ a.length ≤ q.val ∧
        y ∈ rows i ∧ block rows W i y < block rows W i x) := by
  classical
  by_cases e : ∃ d, d ≤ 2*g+7 ∧ Cross rows W i x d
  · obtain ⟨le,y,a,path,nd,off,len,on,lt⟩ := Nat.find_spec e
    exact ⟨⟨Nat.find e,by omega⟩,y,a,off,len.trans le,fun _ b c => Nat.find_min' e ⟨b,c⟩,
      fun _ => ⟨path,nd,len,on,lt⟩⟩
  exact ⟨⟨2*g+8,by omega⟩,x,[],by simp,by simp,fun d le c => (e ⟨d,le,c⟩).elim,fun h => by change 2*g+8 ≤ 2*g+7 at h; omega⟩

theorem select (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup) (W g : ℕ) :
    ∃ T, (∀ i, T i ⊆ (rows i).toFinset) ∧
      (∑ i, (rows i).length) ≤ (4*(2*g+7)*(2*g+9)) * ∑ i, (T i).card ∧ Supply rows W g T := by
  classical
  choose q y a spec using shortest rows W g
  let bad (e : Fin p × Fin n) := (a e.1 e.2).toFinset
  obtain ⟨kept,sub,mass,cut⟩ := cut_incidence Prod.fst ss (by omega : 0 < 2*g+7) bad
    (fun e m => (spec e.1 e.2).1 (List.mem_toFinset.mp m))
    (fun e => (List.toFinset_card_le _).trans (spec e.1 e.2).2.1)
  let S (d : Fin (2*g+9)) (i : Fin p) := (kept i).toFinset.filter fun x => q i x = d
  let m (d) := ∑ i, (S d i).card
  obtain ⟨d,_,best⟩ := exists_max_image univ m univ_nonempty
  have tally : (∑ i, (kept i).length) = ∑ j, m j := by
    unfold m
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [← List.toFinset_card_of_nodup ((sub i).nodup (ss i))]
    exact card_eq_sum_card_fiberwise (f := q i) fun x _ => mem_univ _
  have top : (∑ j, m j) ≤ (2*g+9)*m d := by
    have := sum_le_sum (s := univ) fun j h => best j h
    simpa using this
  refine ⟨S d,fun i x hx => List.mem_toFinset.mpr ((sub i).subset
    (List.mem_toFinset.mp (mem_filter.mp hx).1)),?_,?_⟩
  · rw [mul_assoc]
    exact mass.trans (Nat.mul_le_mul_left _ (tally.trans_le top))
  intro i x hx b le cross R t ht
  obtain ⟨live,eq⟩ := mem_filter.mp ht
  have small := (spec i x).2.2.1 b le cross
  rw [(mem_filter.mp hx).2,← eq] at small
  obtain ⟨path,nd,len,on,lt⟩ := (spec R t).2.2.2 (small.trans le)
  refine ⟨_,_,path,nd,(spec R t).1,len.trans small,on,lt,?_⟩
  intro j hit
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  exact cut R t (List.mem_toFinset.mp live) j z (List.mem_toFinset.mp (mem_filter.mp hz).1)
    (List.mem_toFinset.mpr hit)

end OnlineReachabilityPreservers.Span
