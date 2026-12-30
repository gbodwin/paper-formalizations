import WrapRoad
set_option autoImplicit false
namespace Bridge.Clean.Hop.Core
open Time.Nest.Scale
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p k T m d H : Nat} {r q a : P} {x y z u v w : V}
  {f : V → V} {l t b : List P} {c g h : List V}


def Fold (E : Edge P V) (f : V → V) (l : List P) (c : List V) :=
  ∃ i d, i ⊆ l ∧ d ⊆ c ∧ d.Nodup ∧ 0 < i.length ∧ i.length+1=d.length ∧ Span E f i d

variable {j : List P}
theorem repeatFold (O : Orders E)
    (edge : E r u y) (a : Road E f l c y w) (nd : (r::l).Nodup)
    (b : E r w v) (t : Road E f j h v z) (eq : f x = f u)
    (small : ShorterFree E f (r::(l++r::j)) x z)
    (simple : (f x::((c++f w::h)++[f z])).Nodup) :
    Fold E f (r::(l++r::j)) (f x::(c++f w::h)) := by
  have ne : f u ≠ f v := by
    intro same
    apply (List.nodup_cons.mp simple).1
    rw [eq,same,List.append_assoc]
    exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _ t.start))
  have back := (O.compare edge b (fun e => ne (congrArg _ e))).resolve_left (by
    intro e
    have le := small (.go eq e t) (List.cons_subset_cons _
      (List.Subset.trans (List.subset_cons_of_subset _ (List.Subset.refl _))
        (List.subset_append_right _ _)))
    simp only [List.length_cons,List.length_append] at le; omega)
  have sub : (f u::(c++[f w])).Sublist (f x::(c++f w::h)) := by
    rw [eq]
    exact List.Sublist.cons_cons _ ((List.Sublist.cons_cons _ (List.nil_sublist h)).append_left c)
  refine ⟨_,_,List.cons_subset_cons _ (List.subset_append_left _ _),sub.subset,
    sub.nodup ?_,by simp,?_,fan a (O.trans b back) edge O nd⟩
  · exact (List.sublist_append_left _ _).nodup simple
  simp [a.len]

theorem foldOrSimple (O : Orders E) (a : Road E f l c x y)
    (small : ShorterFree E f l x y) : l.Nodup ∨ Fold E f l c := by
  induction a with
  | stay => exact .inl (by simp)
  | @go x y z u r l c eq e t ih =>
    rcases ih (shortTail small eq e) with nd|⟨i,d,s,b,w⟩
    · by_cases m : r ∈ l
      · obtain ⟨i,j,g,h,a,b,rfl,rfl,p,q,v⟩ := t.takeEdge m
        have n := (List.nodup_append.mp nd)
        have ni : (r::i).Nodup :=
          List.nodup_cons.mpr ⟨fun m => n.2.2 _ m _ (by simp) rfl,n.1⟩
        exact .inr (repeatFold O e p ni q v eq small (simpleRoad (.go eq e t) small))
      exact .inl (List.nodup_cons.mpr ⟨m,nd⟩)
    exact .inr ⟨i,d,List.subset_cons_of_subset _ s,List.subset_cons_of_subset _ b,w⟩

end Bridge.Clean.Hop.Core
