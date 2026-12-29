import RestoreWindows
namespace DynamicSpanners.Restore
open Regroup Regroup.Link Finset
variable {V : Type*} [LinearOrder V] [Fintype V]

theorem has_color {K d : ℕ} {w : Bank V} {R : Graph V} {S : Finset V} {u v : V}
    (dk : d<K) (ok : w.ok) (h : Paid d w.graph R) (hit : Hit d (panels K w) S)
    (e : Adj w.graph u v) (no : ¬Adj R u v) :
    ∃ c, label (panels K w) S u v c := by
  obtain ⟨X,p,m,g⟩ := incidence ok dk e
  have t : (lamp S X).Nonempty := by
    rw [←card_pos,lamp,first_size]
    exact lt_min (by decide) (card_pos.mpr (hit _ p (g (omitted_large h e no))))
  obtain ⟨c,a⟩ := t
  exact ⟨c,X,p,m,a⟩

theorem five {K d : ℕ} {w : Bank V} {R : Graph V} {S : Finset V}
    (dk : d<K) (ok : w.ok) (h : Paid d w.graph R) (hit : Hit d (panels K w) S) :
    ∀ ⦃u v⦄, Adj w.graph u v → Adj R u v ∨ Within (emit w.graph (panels K w) S) 5 u v := by
  let F := panels K w
  let G := w.graph
  have one {x y : V} (e : (x,y) ∈ G) (m : ¬ Adj R x y) :
      Within (emit G F S) 5 x y := by
    obtain ⟨i,a⟩ := has_color dk ok h hit (.inl e) m
    obtain ⟨j,b⟩ := has_color dk ok h hit (.inr e) (fun w => m w.rev)
    obtain ⟨⟨r,t⟩,w'⟩ := picked (show (bucket G F S (i,j)).Nonempty from
      ⟨(x,y),mem_filter.mpr ⟨e,a,b⟩⟩)
    obtain ⟨l,k⟩ := (mem_filter.mp (pick_sub _ w')).2
    have br : Adj (emit G F S) r t := .inl (mem_union.mpr (.inr
      (mem_biUnion.mpr ⟨(i,j),mem_product.mpr ⟨(port G a).1,(port G b).1⟩,w'⟩)))
    exact ⟨5,le_rfl,.step (port G a).2 (.step (port G l).2.rev
      (.step br (.step (port G k).2 (.step (port G b).2.rev (.nil _)))))⟩
  intro x y e
  by_cases m : Adj R x y
  · exact .inl m
  · exact .inr (e.elim (fun w => one w m) fun w => (one w fun a => m a.rev).rev)

theorem width (K : ℕ) (w : Bank V) :
    (panels K w).card ≤ Fintype.card V * (Fintype.card V+1) := by
  apply le_trans (unionBound _ _ (Fintype.card V+1) ?_) (by rw [card_univ])
  intro u _
  exact card_image_le.trans ((card_range _).le.trans
    (Nat.succ_le_succ ((Nat.div_le_self ..).trans (card_le_univ _))))

theorem small {K : ℕ} {w : Bank V} (kp : 0<K) (ok : w.ok) (S : Finset V) :
    (emit w.graph (panels K w) S).card ≤
    Fintype.card V + (2*w.graph.card)/K + S.card^2 := by
  apply (size ..).trans
  apply Nat.add_le_add_right
  have a := Nat.div_le_div_right (c:=K) (fitted ok kp).2
  rw [Nat.mul_div_cancel _ kp,Nat.add_comm (Fintype.card V*K),Nat.add_mul_div_right _ _ kp,
    Nat.add_comm] at a
  exact a

theorem complete {K d : ℕ} {w : Bank V} {R : Graph V} {S : Finset V}
    (dk : d<K) (ok : w.ok) (h : Paid d w.graph R) (hit : Hit d (panels K w) S) :
    Spanner 5 w.graph (emit w.graph (panels K w) S ∪ R) := by
  have s := (contained (fitted ok (by omega : 0<K)).1 S d).1
  exact adjacency (sub_union s h.1.2.1)
    (splice (five dk ok h hit) (fun _ _ a => ⟨1,by decide,.step a (.nil _)⟩))
end DynamicSpanners.Restore
