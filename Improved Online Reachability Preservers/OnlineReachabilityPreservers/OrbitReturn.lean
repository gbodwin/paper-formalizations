import OnlineReachabilityPreservers.OrbitChoice

/-! Each counted return requires two different labels. A surviving
return in a color class can therefore use the original charge. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Orbit
open Finset Hinge Dapple
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p k D : ℕ} {rows : Fin p → List (Fin n)}

theorem vertex_pair (t : loops rows k) :
    ∃ l, t.val.2.2 0 ≠ l ∧ ∃ a, t.val.2.2 a = l := by
  obtain ⟨inj,_,_,_,bad⟩ := (mem_filter.mp t.property).2
  obtain ⟨b,_⟩ := not_forall.mp bad
  exact ⟨_,inj.ne (Fin.succ_ne_zero b).symm,b.succ,rfl⟩

theorem path_pair (t : walks rows k) :
    ∃ l, t.val.1.1 ≠ l ∧ ∃ e ∈ t.val.2, e.1 = l := by
  obtain ⟨_,_,_,bad⟩ := (mem_filter.mp t.property).2
  push Not at bad
  obtain ⟨e,m,h⟩ := bad
  exact ⟨e.1,fun eq => h (by rw [eq]),e,m,rfl⟩

theorem on_vertices (ss : ∀ i, (rows i).Nodup) (g : Fin p → Fin D) (b : Fin D)
    (l : loops rows k → Fin p) (on : ∀ t, ∃ a, t.val.2.2 a = l t) :
    Hinge.Cover (keep rows g b) k (fun v w => vq rows v ∣ vq rows w)
      (fun t : cells (fun t : loops rows k => t.val.2.2 0) l g b => chain rows t.val)
      (fun t => t.val.val.2.1 0) (fun t => t.val.val.2.2 0) := by
  intro d v a inj len steps same
  by_cases good : ∀ h : Fin d, vq rows (v 0) ∣ vq rows (v h.succ.castSucc)
  · exact Or.inl good
  have old (i) := listBefore_of_sublist (ss (a i)) (sub g b rows (a i)) (steps i)
  let t : loops rows k := ⟨⟨⟨d,by omega⟩,v,a⟩,
    mem_filter.mpr ⟨mem_univ _,inj,len,old,same,good⟩⟩
  obtain ⟨i,hi⟩ := on t
  have live : g (l t) = b := by rw [← hi]; exact used g b (steps i)
  exact .inr ⟨⟨t,mem_filter.mpr ⟨mem_univ _,used g b (steps 0),live⟩⟩,fun _ m => m,0,rfl,.inl rfl⟩

theorem on_paths (l : walks rows k → Fin p) (on : ∀ t, ∃ e ∈ t.val.2, e.1 = l t) :
    Two rows k (fun i j => pq rows i ∣ pq rows j)
      (fun t : walks rows k => t.val.2) (fun t => t.val.1.1) l (fun t => t.val.1.2.1) := by
  intro i a b es ab w h size
  by_cases good : ∀ e ∈ es, pq rows i ∣ pq rows e.1
  · exact .inl good
  let t : walks rows k := ⟨((i,a,b),es),
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,by simpa only
      [Set.Finite.mem_toFinset,Set.mem_ofPred_eq] using size⟩,ab,w,h,good⟩⟩
  obtain ⟨e,m,eq⟩ := on t
  exact .inr ⟨t,fun _ m => m,⟨(i,a,b),List.mem_cons_self,rfl,.inl rfl⟩,
    e,List.mem_cons_of_mem _ m,eq⟩

end OnlineReachabilityPreservers.Orbit
