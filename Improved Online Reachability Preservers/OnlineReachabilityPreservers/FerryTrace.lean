import OnlineReachabilityPreservers.FerryOwner

/-! Following tight edges constructs a route of at most H+1 steps. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Separator.Ferry
open Finset
variable {n p H : ℕ} {S T E : Finset (Point n p)}
  {u v : Label n p → ℕ} {f : Equiv.Perm (Label n p)} {W : Finset (Label n p)}
  {w i : Label n p} {x y : Point n p}

theorem single (hx : x ∈ E) (hy : y ∈ E) (a : Uses i x) (b : Uses i y)
    (c : Owned f W w i) :
    ∃ V I, Route E 1 x y V I ∧ Records f W w V I := by
  rcases a with rfl|rfl
  · have eq : x.2 = y.2 := Sum.inl.inj (b.resolve_right (by simp))
    exact ⟨_,_,.vert hx hy eq,by simpa [Records] using c⟩
  · have eq : x.1 = y.1 := Sum.inr.inj (b.resolve_left (by simp))
    exact ⟨_,_,.path hx hy eq,by simpa [Records] using c⟩

theorem follow (plan : Assignment (Touch S) (Touch T) (Along E) H u v f W)
    (tr : T ⊆ E) (d : ℕ) (c : Owned f W w i) (budget : H ≤ u i + d)
    (on : x ∈ E) (a : Uses i x) :
    ∃ y ∈ T, ∃ l ≤ d+1, ∃ V I, Route E l x y V I ∧ Records f W w V I := by
  induction d generalizing i x with
  | _ =>
    by_cases yes : i ∈ W
    · obtain ⟨y,hy,b⟩ := (plan.wrap i yes).1
      obtain ⟨V,I,r,marks⟩ := single on (tr hy) a b c
      exact ⟨y,hy,1,by omega,V,I,r,marks⟩
    have ne := c.move yes
    obtain ⟨⟨z,hz,b,e⟩,up⟩ := (plan.next i yes).resolve_left ne
    have more := (plan.valid i).trans_lt up
    first
    | have := (plan.valid (f i)).trans (plan.cap _);omega
    | rename_i d ih
      obtain ⟨y,hy,l,len,V,I,r,h⟩ := ih (c.step yes ne) (by omega) hz e
      obtain ⟨A,B,s,g⟩ := single on hz a b c
      refine ⟨y,hy,1+l,by omega,_,_,s.join r,?_,?_⟩
      · intro j m
        exact (mem_union.mp m).elim (g.1 j) (h.1 j)
      · intro j m
        exact (mem_union.mp m).elim (g.2 j) (h.2 j)

end OnlineReachabilityPreservers.Comparison.Separator.Ferry
