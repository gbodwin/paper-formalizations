import DegreeView
namespace DynamicSpanners.Density
open Regroup Regroup.Link Restore Finset
variable {V : Type*} [LinearOrder V] [Fintype V]

theorem cover3 {G : Graph V} {w : Bank V} {k K : ℕ} {S : Finset V}
    (ok : w.ok) (eq : w.graph = extra k G) (dk : k<K)
    (hit : Hit k (views G w K) S) :
    ∀ ⦃u v⦄, Adj G u v → Adj (reserve k G) u v ∨ Within (Align.image3 w.graph (views G w K) S) 3 u v := by
  let F := views G w K
  have spoke {u v i : V} (m : label F S u v i) : Adj (Align.image3 w.graph F S) u i := by
    obtain ⟨X,a,_,b⟩ := m
    exact .inl (mem_union.mpr (.inl (mem_biUnion.mpr ⟨(u,X),a,mem_image.mpr ⟨i,b,rfl⟩⟩)))
  have one {x y : V} (e : (x,y) ∈ G) (m : ¬ Adj (reserve k G) x y) :
      Within (Align.image3 w.graph F S) 3 x y := by
    obtain ⟨g,⟨i,a⟩,_⟩ := marked ok eq dk hit e m
    obtain ⟨⟨r,t⟩,w'⟩ := picked (show (Align.heads w.graph F S (i,y)).Nonempty from
      ⟨(x,y),mem_filter.mpr ⟨g,a,rfl⟩⟩)
    obtain ⟨l,k⟩ := (mem_filter.mp (pick_sub _ w')).2
    change t=y at k
    subst t
    have br : Adj (Align.image3 w.graph F S) r y := .inl (mem_union.mpr (.inr
      (mem_biUnion.mpr ⟨(i,y),mem_product.mpr ⟨(port w.graph a).1,mem_univ _⟩,w'⟩)))
    exact ⟨3,le_rfl,.step (spoke a) (.step (spoke l).rev (.step br (.nil _)))⟩
  intro x y e
  by_cases m : Adj (reserve k G) x y
  · exact .inl m
  · exact .inr (e.elim (fun w => one w m) fun w => (one w fun a => m a.rev).rev)

theorem cover5 {G : Graph V} {w : Bank V} {k K : ℕ} {S : Finset V}
    (ok : w.ok) (eq : w.graph = extra k G) (dk : k<K)
    (hit : Hit k (views G w K) S) :
    ∀ ⦃u v⦄, Adj G u v → Adj (reserve k G) u v ∨ Within (emit w.graph (views G w K) S) 5 u v := by
  let F := views G w K
  have one {x y : V} (e : (x,y) ∈ G) (m : ¬ Adj (reserve k G) x y) :
      Within (emit w.graph F S) 5 x y := by
    obtain ⟨g,⟨i,a⟩,⟨j,b⟩⟩ := marked ok eq dk hit e m
    obtain ⟨⟨r,t⟩,w'⟩ := picked (show (bucket w.graph F S (i,j)).Nonempty from
      ⟨(x,y),mem_filter.mpr ⟨g,a,b⟩⟩)
    obtain ⟨l,k⟩ := (mem_filter.mp (pick_sub _ w')).2
    have br : Adj (emit w.graph F S) r t := .inl (mem_union.mpr (.inr
      (mem_biUnion.mpr ⟨(i,j),mem_product.mpr ⟨(port w.graph a).1,(port w.graph b).1⟩,w'⟩)))
    exact ⟨5,le_rfl,.step (port w.graph a).2 (.step (port w.graph l).2.rev
      (.step br (.step (port w.graph k).2 (.step (port w.graph b).2.rev (.nil _)))))⟩
  intro x y e
  by_cases m : Adj (reserve k G) x y
  · exact .inl m
  · exact .inr (e.elim (fun w => one w m) fun w => (one w fun a => m a.rev).rev)


def Both (G : Graph V) (w : Bank V) (k K : ℕ) (S : Finset V) :=
  let F := views G w K
  let R := reserve k G
  let A := Align.image3 w.graph F S
  let H := emit w.graph F S
  let n := Fintype.card V
  Single R ∧ Sub R G ∧ Degree R (2*k) ∧
    Partial 3 (2*k) (F.card + S.card*n) G A R ∧
    Partial 5 (2*k) (F.card + S.card^2) G H R

theorem both {G : Graph V} {w : Bank V} {k K : ℕ} {S : Finset V}
    (ok : w.ok) (eq : w.graph = extra k G) (dk : k<K) (h : Single G)
    (hit : Hit k (views G w K) S) : Both G w k K S := by
  have s := safe (Nat.zero_lt_of_lt dk) ok eq S
  have r := reserve_ok k h
  let F := views G w K
  have b : (Align.image3 w.graph F S).card ≤ F.card + S.card*Fintype.card V := by
    apply (card_union_le ..).trans
    apply Nat.add_le_add
    · simpa only [spokes,Nat.mul_one] using (unionBound F (fun t => addr t.1 (lamp S t.2)) 1
        fun t _ => card_image_le.trans (by rw [lamp,first_size];exact min_le_left ..))
    · simpa only [card_product,card_univ,Nat.mul_one] using
        (unionBound (S ×ˢ univ) (fun p => pick (Align.heads w.graph F S p)) 1 fun _ _ => pick_one _)
  refine ⟨r.1,r.2.1,r.2.2,?_,?_⟩
  · exact ⟨s.2,r.2.1,cover3 ok eq dk hit,b,r.2.2⟩
  · exact ⟨s.1,r.2.1,cover5 ok eq dk hit,size ..,r.2.2⟩
end DynamicSpanners.Density
