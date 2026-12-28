import RestorableShortestPaths.CoreCorollary9

/-!
# Sensitivity and large replacement-distance increases

If an undirected edge occurs on shortest routes from the same source
to both z and t, then no shortest z to t route can use that edge. This
requires only the hop metric. If deleting an edge adds more than twice
a suffix radius to the distance to t, every vertex at the end of any
surviving route inside that radius is sensitive to the same edge.
-/

namespace RestorableShortestPaths.Distributed.Truncated

universe u
variable {V : Type u} {G : Graph V} {s t z x y : V} {p q r : Route V} {e : Arc V}
    {L : Nat}

def Step (G : Graph V) (x y t : V) : Prop := ∃ b, Shortest G x t ((x,y)::b)

theorem Step.conflict (h : Step G x y t) (h' : Step G y x t) : False := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := h'
  have h₁ := hp.min _ hq.walk.uncons.2.2
  have h₂ := hq.min _ hp.walk.uncons.2.2
  rw [List.length_cons] at h₁ h₂
  omega

theorem steps (hp : Shortest G s t p) (he : (x,y) ∈ p) :
    Step G x y t ∧ Step G y x s := by
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp he
  have h₁ := hp.slot.2.2.2.2
  have hrev := hp.reverse
  rw [rev_append,rev_cons,List.append_assoc] at hrev
  change Shortest G t s (rev b ++ (y,x)::rev a) at hrev
  exact ⟨⟨b,h₁⟩,⟨rev a,hrev.slot.2.2.2.2⟩⟩

theorem sensitive_avoid (hp : Shortest G s z p) (hq : Shortest G s t q)
    (he : ¬ Avoids p e) (he' : ¬ Avoids q e) (hr : Shortest G z t r) : Avoids r e := by
  obtain ⟨x,y⟩ := e
  apply Classical.byContradiction
  intro ha
  rcases not_avoids.mp he with h₁ | h₁ <;>
    rcases not_avoids.mp he' with h₂ | h₂ <;>
    rcases not_avoids.mp ha with h₃ | h₃
  all_goals
    obtain ⟨hp₁,hp₂⟩ := steps hp h₁
    obtain ⟨hq₁,hq₂⟩ := steps hq h₂
    obtain ⟨hr₁,hr₂⟩ := steps hr h₃
    first
    | exact hp₁.conflict hr₂
    | exact hq₁.conflict hr₁
    | exact hp₂.conflict hq₂

theorem gap_touch (h : Shortest G s t p) (h' : Shortest (G.delete e) s t q)
    (hgap : p.length+2*L < q.length)
    (hw : Walk (G.delete e) z t r) (hl : r.length ≤ L)
    {a : Route V} (ha : Shortest G s z a) : ¬ Avoids a e := by
  intro hfree
  have hu := ha.min _ (h.walk.append hw.of_delete.1.reverse)
  have hv := h'.min _ ((ha.walk.delete hfree).append hw)
  rw [List.length_append,rev_length] at hu
  rw [List.length_append] at hv
  omega

theorem gap_avoid (h : Shortest G s t p) (h' : Shortest (G.delete e) s t q)
    (hgap : p.length+2*L < q.length)
    (hw : Walk (G.delete e) z t r) (hl : r.length ≤ L)
    {a b : Route V} (ha : Shortest G s z a) (hb : Shortest G z t b) :
    Avoids b e :=
  sensitive_avoid ha h (gap_touch h h' hgap hw hl ha)
    (gap_touch h h' hgap (.nil t) (Nat.zero_le _) h) hb

theorem remaining_sub (G : Graph V) (R K : Route V) (he : e ∈ R) :
    Subgraph (G.without (R++K)) ((G.without K).delete e) := by
  intro x y h
  exact ⟨G.without_more R K h,((Graph.without_adj _).mp h).2 e (List.mem_append_left K he)⟩

/-- Distinct presentations are allowed, including reversed traversals
of an edge in the surviving path. -/
theorem survives_more {R K : Route V} (hp : Walk (G.without K) s t p)
    (ha : ∀ e ∈ R, Avoids p e) : Walk (G.without (R ++ K)) s t p := by
  apply hp.transfer
  intro a hm
  obtain ⟨he,hfree⟩ := (Graph.without_adj _).mp (hp.mem_adj hm)
  refine (Graph.without_adj _).mpr ⟨he,List.forall_mem_append.mpr ⟨?_,hfree⟩⟩
  intro e he heq
  exact not_avoids.mpr (heq.imp (fun h => h ▸ hm) (fun h => h ▸ hm)) (ha e he)

end RestorableShortestPaths.Distributed.Truncated
