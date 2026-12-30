import ShortestRoad
set_option autoImplicit false
namespace Bridge.Clean.Hop.Core
open Time.Nest.Scale
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p k T m d H : Nat} {r q a : P} {x y z u v w : V}
  {f : V → V} {l t b : List P} {c g h : List V}


theorem around (a : Road E f l c x y) (b : E r y x) (nd : (r::l).Nodup) :
    Span E f (r::l) (c++[f y]) := by
  have w := a.plus (Road.go (f := f) rfl b (.stay (x := x) rfl))
  have perm : (r::l).Perm (l++[r]) := List.perm_append_comm (l₁ := [r]) (l₂ := l)
  intro u v m n
  obtain ⟨i,d,s,t,g,o,p⟩ := ring w (perm.nodup_iff.mp nd) m n
  exact ⟨i,d,fun _ h => perm.mem_iff.mpr (s h),t,g,o,p⟩

theorem fan (a : Road E f l c x y) (b : E r y u) (e : E r u x)
    (O : Orders E) (nd : (r::l).Nodup) :
    Span E f (r::l) (f u::(c++[f y])) := by
  intro v w m n
  have nc := List.nodup_cons.mp nd
  rcases List.mem_cons.mp m with eq|m
  · rcases List.mem_cons.mp n with same|n
    · exact ⟨[],[],by simp,by simp,.stay (eq.trans same.symm),by simp,by simp⟩
    obtain ⟨i,j,d,h,rfl,rfl,t,_,_⟩ := a.toPoint n
    obtain ⟨k,g,s,z,p,q⟩ := (Road.go eq e t).trim
    have sub : r::i ⊆ r::(i++j) := List.cons_subset_cons _ (List.subset_append_left _ _)
    rw [eq] at z
    exact ⟨_,_,List.Subset.trans s.subset sub,List.Subset.trans z
      (List.cons_subset_cons _ (List.Subset.trans (List.subset_append_left _ _)
        (List.subset_append_left _ _))),p,s.nodup
        (List.nodup_cons.mpr ⟨fun h => nc.1 (List.mem_append.mpr (.inl h)),
        (List.nodup_append.mp nc.2).1⟩),q⟩
  rcases List.mem_cons.mp n with eq|n
  · obtain ⟨i,j,d,h,rfl,rfl,_,t,_⟩ := a.toPoint m
    have arc : Road E f [r] [f y] y w := .go rfl b (.stay eq.symm)
    obtain ⟨k,g,s,z,p,q⟩ := (t.plus arc).trim
    have perm : (r::j).Perm (j++[r]) := List.perm_append_comm (l₁ := [r]) (l₂ := j)
    refine ⟨_,_,?_,?_,p,s.nodup (perm.nodup_iff.mp (List.nodup_cons.mpr
      ⟨fun h => nc.1 (List.mem_append.mpr (.inr h)),(List.nodup_append.mp nc.2).2.1⟩)),q⟩
    · intro a h
      exact List.cons_subset_cons _ (List.subset_append_right _ _) (perm.mem_iff.mpr (s.subset h))
    intro a h
    apply List.mem_cons_of_mem
    rw [List.append_assoc]; exact List.mem_append.mpr (.inr (z h))
  obtain ⟨_,_,s,t,g,o,p⟩ := around a (O.trans b e) nd m n
  exact ⟨_,_,s,fun _ h => List.mem_cons_of_mem _ (t h),g,o,p⟩

end Bridge.Clean.Hop.Core
