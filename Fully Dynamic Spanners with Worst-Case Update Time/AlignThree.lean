import Restore
namespace DynamicSpanners.Align
open Regroup Regroup.Link Restore Finset
variable {V : Type*} [LinearOrder V] [Fintype V]

/-- The second key is the head itself, even when it has no sampled neighbor. -/
noncomputable def heads (G : Graph V) (F : Book V) (S : Finset V) (p : V × V) :=
  G.filter fun e => label F S e.1 e.2 p.1 ∧ e.2 = p.2
noncomputable def image3 (G : Graph V) (F : Book V) (S : Finset V) :=
  spokes S F ∪ (S ×ˢ univ).biUnion fun p => pick (heads G F S p)

theorem side {F : Book V} {G : Graph V} (h : Describes G F) (S : Finset V) :
    Sub (image3 G F S) G := by
  apply sub_union
  · exact (Sub.of_subset subset_union_left).trans (contained h S 0).1
  · apply Sub.of_subset
    exact biUnion_subset.mpr fun p _ => (pick_sub _).trans (filter_subset ..)

theorem bound {K : ℕ} {w : Bank V} (kp : 0<K) (ok : w.ok) (S : Finset V) :
    (image3 w.graph (panels K w) S).card ≤
    Fintype.card V + (2*w.graph.card)/K + S.card * Fintype.card V := by
  let F := panels K w
  apply (card_union_le ..).trans
  apply Nat.add_le_add
  · have a := Nat.div_le_div_right (c:=K) (fitted ok kp).2
    rw [Nat.mul_div_cancel _ kp,Nat.add_comm (Fintype.card V*K),Nat.add_mul_div_right _ _ kp,
      Nat.add_comm] at a
    apply le_trans _ a
    simpa only [spokes,Nat.mul_one] using (unionBound F (fun r => addr r.1 (lamp S r.2)) 1
      fun r _ => card_image_le.trans (by rw [lamp,first_size]; exact min_le_left ..))
  · simpa only [card_product,card_univ,Nat.mul_one] using
      (unionBound (S ×ˢ univ) (fun p => pick (heads w.graph F S p)) 1 fun _ _ => pick_one _)

theorem three {K d : ℕ} {w : Bank V} {R : Graph V} {S : Finset V}
    (dk : d<K) (ok : w.ok) (h : Paid d w.graph R) (hit : Hit d (panels K w) S) :
    ∀ ⦃u v⦄, Adj w.graph u v → Adj R u v ∨ Within (image3 w.graph (panels K w) S) 3 u v := by
  let F := panels K w
  let G := w.graph
  have spoke {u v i : V} (m : label F S u v i) : Adj (image3 G F S) u i := by
    obtain ⟨X,a,_,b⟩ := m
    exact .inl (mem_union.mpr (.inl (mem_biUnion.mpr ⟨(u,X),a,mem_image.mpr ⟨i,b,rfl⟩⟩)))
  have one {x y : V} (e : (x,y) ∈ G) (m : ¬ Adj R x y) :
      Within (image3 G F S) 3 x y := by
    obtain ⟨i,a⟩ := has_color dk ok h hit (.inl e) m
    obtain ⟨⟨r,t⟩,w'⟩ := picked (show (heads G F S (i,y)).Nonempty from
      ⟨(x,y),mem_filter.mpr ⟨e,a,rfl⟩⟩)
    obtain ⟨l,k⟩ := (mem_filter.mp (pick_sub _ w')).2
    change t=y at k
    subst t
    have br : Adj (image3 G F S) r y := .inl (mem_union.mpr (.inr
      (mem_biUnion.mpr ⟨(i,y),mem_product.mpr ⟨(port G a).1,mem_univ _⟩,w'⟩)))
    exact ⟨3,le_rfl,.step (spoke a) (.step (spoke l).rev (.step br (.nil _)))⟩
  intro x y e
  by_cases m : Adj R x y
  · exact .inl m
  · exact .inr (e.elim (fun w => one w m) fun w => (one w fun a => m a.rev).rev)
end DynamicSpanners.Align
