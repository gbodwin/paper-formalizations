import Pieces
namespace MLWAS.Continuous.Original
open Finset Pack
open scoped Classical
noncomputable section
variable {V : Type} {G : Graph V} {H F : Edges V} {x y z : V} {a b c m : ℕ} {d i j : ℝ}

def Join (G : Graph V) (H : Edges V) (x y : V) (d : ℝ) (u v : V) :=
  ∃ r t i j k, Walk G H x r i ∧ Walk G G.E r t j ∧ Walk G H t y k ∧
    i+j+k=d ∧ s(r,u) ∈ H ∧ s(t,v) ∈ H

def Gift (G : Graph V) (H : Edges V) (x y : V) (d : ℝ) (m : ℕ) :=
  Walk G H x y d ∨ ∃ A B : Finset V, m ≤ A.card ∧ m ≤ B.card ∧
    ∀ u ∈ A, ∀ v ∈ B, Join G H x y d u v

theorem free_sides (li : Light G H c) (p : Count G H x y d m) :
    Gift G H x y d c := by
  cases m with
  | zero => exact Or.inl p.free
  | succ m =>
    obtain ⟨u,v,i,j,r,e,f,q,h⟩ := split_first p
    obtain ⟨A,sz,a⟩ := li _ _ e f
    right
    cases m with
    | zero =>
      obtain ⟨B,sz',b⟩ := li v u (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap])
      exact ⟨_,_,sz.ge,sz'.ge,fun _ hu _ hv =>
        ⟨_,_,_,_,_,r.free,.edge e,q.free,h,(a _ hu).1,(b _ hv).1⟩⟩
    | succ t =>
      obtain ⟨s,w,l,n,r',e',f',q',h'⟩ := split_first q.rev
      obtain ⟨B,sz',b⟩ := li _ _ e' f'
      exact ⟨_,_,sz.ge,sz'.ge,fun _ hu _ hv =>
        ⟨_,_,_,_,_,r.free,(Walk.edge e).append ((Walk.cons e' q'.walk).rev),
          r'.free.rev,by linarith,(a _ hu).1,(b _ hv).1⟩⟩

theorem join_pieces {J K : Edges V} {u v r t : V} {k : ℝ}
    (a : Anchor G H J x r i u) (b : Anchor G H K y t j v)
    (p : Walk G G.E r t k) (l : i+k+j=d) :
    Join G (H ∪ (J ∪ K)) x y d u v := by
  obtain ⟨_,_,_,w,z,eq,e,_⟩ := a
  obtain ⟨_,_,_,w',z',eq',e',_⟩ := b
  exact ⟨_,_,_,_,_,w.mono (union_subset_union Subset.rfl subset_union_left),
    (z.append p).append z'.rev,w'.rev.mono (union_subset_union Subset.rfl subset_union_right),
    by linarith,mem_union_left _ e,mem_union_left _ e'⟩

theorem package_pair (sub : H ⊆ G.E) (li : Light G H c)
    (p : Count G H x y d m) (sh : Short G G.E x y d) (a : ℕ) :
    ∃ J ⊆ G.E, J.card ≤ 6*a ∧ Gift G (H ∪ J) x y d (max 1 a*c) := by
  by_cases small : m ≤ 6*a
  · obtain ⟨J,s,b,w⟩ := buy_segment p
    exact ⟨J,s,b.trans small,Or.inl w⟩
  by_cases zero : a = 0
  · subst a
    exact ⟨∅,empty_subset _,by simp,by simpa using free_sides li p⟩
  obtain ⟨r,i,t,p1,q,eq⟩ := split_at (a:=3*a) (b:=m-3*a) p (by omega)
  obtain ⟨v,k,j,p2,p3,eq'⟩ := split_at (a:=m-6*a) (b:=3*a) q (by omega)
  have sh1 : Short G G.E x r i := by
    intro _ w
    have := sh _ (w.append q.walk)
    linarith
  have sh3 : Short G G.E y v j := by
    intro _ w
    have := sh _ ((p1.walk.append p2.walk).append w.rev)
    linarith
  obtain ⟨J,sj,bj,A,sz,a1⟩ := piece sub li p1 sh1
  obtain ⟨K,sk,bk,B,sz',a2⟩ := piece sub li p3.rev sh3
  rw [max_eq_right (by omega : 1 ≤ a)]
  exact ⟨J ∪ K,union_subset sj sk,(card_union_le ..).trans (by omega),Or.inr
    ⟨A,B,sz,sz',fun _ hu _ hv => join_pieces (a1 _ hu).1 (a2 _ hv).1 p2.walk (by linarith)⟩⟩

end
end MLWAS.Continuous.Original
