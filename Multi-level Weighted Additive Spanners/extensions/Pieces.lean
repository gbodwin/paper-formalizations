import Base
namespace MLWAS.Continuous.Original
open Finset Pack
open scoped Classical
noncomputable section
variable {V : Type} {G : Graph V} {H F : Edges V} {x y z : V} {a b c m : ℕ} {d i j : ℝ}

theorem split_at (p : Count G H x y d m) (h : a+b=m) :
    ∃ u i j, Count G H x u i a ∧ Count G H u y j b ∧ i+j=d := by
  induction a generalizing x d m with
  | zero =>
    rw [zero_add] at h
    subst m
    exact ⟨_,_,_,.nil _,p,zero_add _⟩
  | succ a ih =>
    rw [show m = (a+b)+1 by omega] at p
    obtain ⟨u,v,i,j,f,e,n,q,eq⟩ := split_first p
    obtain ⟨r,k,l,s,t,w⟩ := ih q rfl
    have b := f.append (.cons e s)
    simp only [fee,n,ite_false,zero_add,add_comm 1] at b
    exact ⟨_,_,_,b,t,by linarith⟩

theorem buy_segment (p : Count G H x y d a) :
    ∃ F ⊆ G.E, F.card ≤ a ∧ Walk G (H ∪ F) x y d := by
  induction p with
  | nil => exact ⟨∅,empty_subset _,by simp,.nil _⟩
  | @cons x z y t r e q ih =>
    obtain ⟨F,sub,c,w⟩ := ih
    by_cases h : s(x,z) ∈ H
    · exact ⟨F,sub,by simpa [fee,h],.cons (mem_union_left _ h) w⟩
    refine ⟨insert s(x,z) F,insert_subset e sub,?_,
      .cons (mem_union_right _ (mem_insert_self ..))
        (w.mono (union_subset_union Subset.rfl (subset_insert ..)))⟩
    simp only [fee,h,ite_false]
    have := card_insert_le s(x,z) F
    omega

/-- z is adjacent via the light seed to an anchor on a shortest segment. -/
def Anchor (G : Graph V) (H F : Edges V) (x y : V) (d : ℝ) (z : V) :=
  ∃ u i j, Walk G (H ∪ F) x u i ∧ Walk G G.E u y j ∧ i+j=d ∧ s(u,z) ∈ H ∧ G.w s(u,z) < i

/-- On every third missing edge, the light neighbors can be charged to
    disjoint intervals of the shortest-path distance from the start. -/
theorem piece (sub : H ⊆ G.E) (li : Light G H c)
    (p : Count G H x y d (3*a)) (sh : Short G G.E x y d) :
    ∃ F ⊆ G.E, F.card ≤ 3*a ∧ ∃ A : Finset V, a*c ≤ A.card ∧
      ∀ z ∈ A, Anchor G H F x y d z ∧ 0 < dist0 G x z := by
  induction a generalizing x d with
  | zero => exact ⟨∅,empty_subset _,by simp,∅,by simp,by simp⟩
  | succ a ih =>
    rw [Nat.mul_succ] at p
    obtain ⟨u,v,r,f,g,l,m,n,P,Q,T,cnt,eq,e,miss,lo,hi⟩ := triple p
    obtain ⟨A,sz,adj⟩ := li _ _ e miss
    have short : Short G G.E r y l := by
      intro t w
      have := sh _ ((P.walk.append Q.walk).append w)
      linarith
    obtain ⟨K,sk,bk,B,bs,more⟩ := ih T short
    obtain ⟨J,sj,bj,w⟩ := buy_segment P
    obtain ⟨M,sm,bm,h⟩ := buy_segment Q
    let F := J ∪ M ∪ K
    have bound : F.card ≤ 3*(a+1) := by
      have := card_union_le (J ∪ M) K
      have := card_union_le J M
      unfold F; omega
    have pre := w.mono (show H ∪ J ⊆ H ∪ F from union_subset_union Subset.rfl
      (Subset.trans subset_union_left subset_union_left))
    have mid := h.mono (show H ∪ M ⊆ H ∪ F from union_subset_union Subset.rfl
      (Subset.trans subset_union_right subset_union_left))
    have small : ∀ z ∈ A, Anchor G H F x y d z ∧ 0 < dist0 G x z ∧ dist0 G x z ≤ f+g := by
      intro z hz
      obtain ⟨edge,b⟩ := adj _ hz
      have wz := Walk.edge (G:=G) (sub edge)
      obtain ⟨wz',h'⟩ := dist0_spec (show Within G G.E x z (f+G.w s(u,z)) from
        ⟨_,le_rfl,P.walk.append wz⟩)
      have := sh _ (((wz'.append wz.rev).append Q.walk).append T.walk)
      exact ⟨⟨_,_,_,pre,Q.walk.append T.walk,by linarith,edge,by linarith⟩,by linarith,by linarith⟩
    have large : ∀ z ∈ B, Anchor G H F x y d z ∧ f+g < dist0 G x z := by
      intro z hz
      obtain ⟨⟨t,i,j,w1,w2,len,edge,offset⟩,_⟩ := more z hz
      have subK : H ∪ K ⊆ H ∪ F := union_subset_union Subset.rfl subset_union_right
      refine ⟨⟨_,_,_,(pre.append mid).append (w1.mono subK),w2,by linarith,edge,by linarith [nonneg Subset.rfl P.walk,nonneg Subset.rfl Q.walk]⟩,?_⟩
      -- A neighbor can lie off the geodesic. Use its interval lower endpoint.
      have wz := Walk.edge (G:=G) (sub edge)
      have w0 := (w1.mono (union_subset sub sk)).append wz
      have w3 := (P.walk.append Q.walk).append w0
      obtain ⟨w4,_⟩ := dist0_spec (show Within G G.E x z (f+g+(i+G.w s(t,z))) from ⟨_,le_rfl,w3⟩)
      have := sh _ ((w4.append wz.rev).append w2)
      linarith
    have dis : Disjoint A B := disjoint_left.mpr fun z za zb =>
      (large z zb).2.not_ge (small z za).2.2
    refine ⟨F,union_subset (union_subset sj sm) sk,bound,A ∪ B,?_,?_⟩
    · rw [card_union_of_disjoint dis,sz,Nat.succ_mul]; omega
    intro z hz
    rcases mem_union.mp hz with h1|h2
    · exact ⟨(small z h1).1,(small z h1).2.1⟩
    exact ⟨(large z h2).1,(add_nonneg (nonneg Subset.rfl P.walk)
      (nonneg Subset.rfl Q.walk)).trans_lt (large z h2).2⟩

end
end MLWAS.Continuous.Original
