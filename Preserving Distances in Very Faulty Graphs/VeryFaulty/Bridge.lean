import VeryFaulty.Tree

namespace VeryFaulty.Weighted
open Finset
variable {V : Type}
abbrev U (V : Type) := Finset (Sym2 V)
abbrev edge (x y : V) := s(x,y)
variable {G T S : U V} {w : Sym2 V → ℝ} {s x y z t u v : V} {a b : D}

theorem Route.rev (p : Route edge G w s t a) : Route edge G w t s a := by
  induction p with
  | nil => exact .nil
  | @step x y d _ hg ih =>
    have h : edge x y = edge y x := Sym2.eq_swap
    rw [add_comm,h]
    rw [h] at hg
    simpa only [zero_add] using (Route.step .nil hg).join ih

/-- Some optimal route crosses the edge in this direction. -/
def Via (G : U V) (w : Sym2 V → ℝ) (s t u v : V) : Prop :=
  ∃ a b, Route edge G w s u a ∧ Route edge G w v t b ∧
    ∀ ⦃d⦄, Route edge G w s t d → a + len (w s(u,v)) + b ≤ d

theorem Via.rev (h : Via G w s t u v) : Via G w t s v u := by
  obtain ⟨a,b,p,q,ho⟩ := h
  refine ⟨b,a,q.rev,p.rev,?_⟩
  intro d r
  rw [Sym2.eq_swap (a := v) (b := u),show b + len (w s(u,v)) + a =
    a + len (w s(u,v)) + b by ac_rfl]
  exact ho r.rev

theorem incompatible (h : Via G w s t u v) (g : Via G w s z v u)
    (hw : 0 ≤ w s(u,v)) : False := by
  obtain ⟨a,b,p,q,h⟩ := h
  obtain ⟨c,d,r,l,g⟩ := g
  have h₁ := (add_le_add_iff_right b).mp (h (r.join q))
  have h₂ := (add_le_add_iff_right d).mp (g (p.join l))
  rw [Sym2.eq_swap (a := v) (b := u)] at h₂
  exact (not_lt_of_ge h₂) ((lt_add_of_pos_right a (positive hw)).trans
    (h₁.trans_lt (lt_add_of_pos_right c (positive hw))))

theorem no_triangle (h : Via G w s t u v)
    (g : Via G w s z u v ∨ Via G w s z v u)
    (l : Via G w t z u v ∨ Via G w t z v u) (hw : 0 ≤ w s(u,v)) : False := by
  rcases g with g|g
  · rcases l with l|l
    · exact incompatible l h.rev hw
    · exact incompatible l.rev g.rev hw
  · exact incompatible h g hw

variable [DecidableEq V] {f : Sym2 V}

/-- Split a concrete walk at a traversal of f, unless it is still available. -/
theorem split_edge (p : Route edge T w s t a) (f : Sym2 V) :
    Route edge (T.erase f) w s t a ∨
    ∃ u v b c, f = s(u,v) ∧ Route edge T w s u b ∧ Route edge T w v t c ∧
      a = b + len (w f) + c := by
  induction p with
  | nil => exact .inl .nil
  | @step x y d q h ih =>
    by_cases hf : f = edge x y
    · exact .inr ⟨x,y,d,0,hf,q,.nil,by rw [add_zero,hf]⟩
    rcases ih with p | ⟨u,v,b,c,he,r,l,hd⟩
    · exact .inl (p.step (mem_erase.mpr ⟨Ne.symm hf,h⟩))
    · exact .inr ⟨u,v,b,_,he,r,l.step h,by rw [hd,add_assoc]⟩

def Safe (G T : U V) (w : Sym2 V → ℝ) (s z : V) (f : Sym2 V) : Prop :=
  ∃ d, Best edge G (T.erase f) w s z d

theorem via_of_unsafe (sub : T ⊆ G) (treeT : Covers edge G T w s)
    (p : Route edge G w s z a) (hs : ¬ Safe G T w s z f) :
    ∃ u v, f = s(u,v) ∧ Via G w s z u v := by
  obtain ⟨d,q,hq⟩ := treeT p
  rcases split_edge q f with l | ⟨u,v,b,c,rfl,r,l,hd⟩
  · exact (hs ⟨d,l,hq⟩).elim
  · exact ⟨u,v,rfl,b,c,r.mono sub,l.mono sub,fun _ r => hd ▸ hq r⟩

theorem orientation (sub : T ⊆ G) (treeT : Covers edge G T w s)
    (p : Route edge G w s z a) (hs : ¬ Safe G T w s z s(u,v)) :
    Via G w s z u v ∨ Via G w s z v u := by
  obtain ⟨x,y,h,hv⟩ := via_of_unsafe sub treeT p hs
  rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact .inl hv
  · exact .inr hv

omit [DecidableEq V] in
/-- Any walk crossing a vertex cut has a first departing edge. -/
theorem transition (p : Route edge T w s t a) (P : V → Prop) (hs : P s) (ht : ¬ P t) :
    ∃ x y b c, P x ∧ ¬ P y ∧ edge x y ∈ T ∧ Route edge T w s x b ∧
      Route edge T w y t c ∧ a = b + len (w (edge x y)) + c := by
  induction p with
  | nil => exact (ht hs).elim
  | @step u v d q he ih =>
    by_cases hu : P u
    · exact ⟨u,v,d,0,hu,ht,he,q,.nil,by rw [add_zero]⟩
    obtain ⟨x,y,b,c,hx,hy,h,r,l,hd⟩ := ih hu
    exact ⟨x,y,b,_,hx,hy,h,r,l.step he,by rw [hd,add_assoc]⟩

/-- Usable replacement for Lemma 4.2. We only need a safe optimal
prefix and suffix in the chosen trees. The lemma applies whenever
the source tree does not already give a safe shortest path. -/
theorem bridge (hw : ∀ i ∈ G, 0 ≤ w i) (hf : f ∈ G)
    (ss : S ⊆ G) (st : T ⊆ G) (cs : Covers edge G S w s) (ct : Covers edge G T w t)
    (p : Route edge (G.erase f) w s t a) (unsafeT : ¬ Safe G S w s t f) :
    ∃ x y b c, edge x y ∈ G.erase f ∧ Route edge (S.erase f) w s x b ∧
    Route edge (T.erase f) w t y c ∧ b + len (w (edge x y)) + c ≤ a := by
  have safeS : Safe G S w s s f := ⟨0,.nil,fun _ q => q.nonneg hw⟩
  obtain ⟨x,y,b,c,⟨d,r,hr⟩,hy,he,q,l,ha⟩ :=
    transition p (fun v => Safe G S w s v f) safeS unsafeT
  have safeY : Safe G T w t y f := by
    by_contra hn
    obtain ⟨u,v,rfl,hvia⟩ := via_of_unsafe ss cs (p.mono (erase_subset _ _)) unsafeT
    exact no_triangle hvia (orientation ss cs ((q.step he).mono (erase_subset _ _)) hy)
      (orientation st ct (l.rev.mono (erase_subset _ _)) hn) (hw _ hf)
  obtain ⟨g,m,hm⟩ := safeY
  refine ⟨x,y,d,g,he,r,m,?_⟩
  rw [ha]
  exact add_le_add (add_le_add_left (hr (q.mono (erase_subset _ _))) _)
    (hm (l.rev.mono (erase_subset _ _)))

end VeryFaulty.Weighted
