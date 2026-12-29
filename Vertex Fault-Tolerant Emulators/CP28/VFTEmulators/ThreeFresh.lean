import VFTEmulators.ArmSuppression
namespace VFTEmulators.FilterFan
open Finset VFTEmulators.Inter Chrono
open scoped Classical
noncomputable section
variable {V B : Type} [DecidableEq V] [DecidableEq B]
  {S : Graph V} {k : ℕ} (D : View B S k) (τ : ℕ) {x u v y : B}

theorem arm (a : Adj D.G x u) (ne : D.π x ≠ D.π u)
    (ok : Disjoint {D.π x,D.π u} (D.F s(x,u))) :
    [s(x,u)] ∈ chosen D τ 1 (D.π x,D.π u) := by
  have m : [s(x,u)] ∈ Chrono.fresh D τ 0 s(x,u) (D.π x,D.π u) := by
    rw [Chrono.fresh,now D τ a.2]
    refine mem_filter.mpr ⟨?_,?_,⟨x,u,.cons a .nil,rfl⟩,by simp [Inter.Top]⟩
    · obtain ⟨o,eq⟩ := dir_pair x u
      refine mem_biUnion.mpr ⟨0, mem_univ _,mem_biUnion.mpr ⟨o,mem_univ _,?_⟩⟩
      simp [splice,eq,chosen]
    · refine ⟨⟨_,_,.one a⟩,?_,?_⟩
      · simp [support,parents_pair,ne]
      simpa [support,parents_pair] using ok
  by_contra miss
  have h : [s(x,u)] ∈ rejected D τ 0 s(x,u) (D.π x,D.π u) := mem_sdiff.mpr ⟨m,miss⟩
  rw [Chrono.singleton] at h
  exact notMem_empty _ h

theorem entered [Fintype V] (a : Adj D.G x u) (c : Adj D.G u v) (b : Adj D.G v y)
    (la : D.rank s(x,u) < D.rank s(u,v)) (lb : D.rank s(v,y) < D.rank s(u,v))
    (distinct : [D.π x,D.π u,D.π v,D.π y].Nodup)
    (avoid : ∀ e ∈ [s(x,u),s(u,v),s(v,y)], Disjoint {D.π x,D.π u,D.π v,D.π y} (D.F e)) :
    (D.π x,D.π y) ∈ psi D τ 2 s(u,v) := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at distinct
  have left := arm D τ a distinct.1.1 ((avoid s(x,u) (by simp)).mono_left (by
    intro i hi; simp at hi ⊢;tauto))
  have right := arm D τ b distinct.2.2.1 ((avoid s(v,y) (by simp)).mono_left (by
    intro i hi; simp at hi ⊢;tauto))
  refine mem_filter.mpr ⟨mem_univ _,[s(x,u),s(u,v),s(v,y)],?_⟩
  rw [Chrono.fresh,now D τ c.2]
  refine mem_filter.mpr ⟨?_,?_,⟨x,y,.cons a (.cons c (.cons b .nil)),rfl⟩,?_⟩
  · obtain ⟨o,eq⟩ := dir_pair u v
    refine mem_biUnion.mpr ⟨1,mem_univ _,mem_biUnion.mpr ⟨o,mem_univ _,?_⟩⟩
    unfold splice
    rw [ite_eq_left (by decide),eq]
    exact mem_image.mpr ⟨([s(x,u)],[s(v,y)]),mem_product.mpr ⟨left,right⟩,rfl⟩
  · have eq : support D.π [s(x,u),s(u,v),s(v,y)] = {D.π x,D.π u,D.π v,D.π y} := by
      ext i;simp [support,parents_pair];tauto
    refine ⟨?_,?_,by rw [eq];exact avoid⟩
    · have n : s(x,u) ≠ s(v,y) := by
        intro h
        rcases Sym2.eq_iff.mp h with h|h
        · exact distinct.1.2.1 (congrArg D.π h.1)
        exact distinct.1.2.2 (congrArg D.π h.1)
      have p : s(u,v) ≠ s(v,y) := fun h => lb.ne (congrArg D.rank h.symm)
      have q : s(x,u) ≠ s(u,v) := fun h => la.ne (congrArg D.rank h)
      rw [Sym2.eq_swap (a := x) (b := u),Sym2.eq_swap (a := u) (b := v),
        Sym2.eq_swap (a := v) (b := y)]
      refine ⟨_,_,.more (.more (.one b.rev) c.rev ?_ ?_) a.rev ?_ ?_⟩
      · simpa only [Sym2.eq_swap (a := v) (b := u),Sym2.eq_swap (a := y) (b := v),
          List.mem_singleton] using p
      · simpa [compares,Sym2.eq_swap (a := v) (b := u),Sym2.eq_swap (a := y) (b := v)] using lb
      · simp only [Sym2.eq_swap (a := u) (b := x),Sym2.eq_swap (a := v) (b := u),
          Sym2.eq_swap (a := y) (b := v),List.mem_cons,List.not_mem_nil,or_false];exact not_or.mpr ⟨q,n⟩
      simpa [compares,Sym2.eq_swap (a := u) (b := x),Sym2.eq_swap (a := v) (b := u)] using la
    rw [eq]
    obtain ⟨⟨a1,a2,a3⟩,⟨b1,b2⟩,c1,_⟩ := distinct
    simp [a1,a2,a3,b1,b2,c1]
  exact ⟨by simp,by simpa using And.intro la.le lb.le⟩
end
end VFTEmulators.FilterFan
