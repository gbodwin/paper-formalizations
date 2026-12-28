import RestorableShortestPaths.CoreLowerRows

/-!
# Two-fault keys and visibility

Every successful record lookup, including a base fallback, describes a
walk in the base graph. Thus each successful opposite query certifies that
the other failed edge is close to this vertex in the base graph. If the
other edge occurs on the base shortest path of this vertex or an adjacent
vertex, it must be visible there. This justifies exactly the reads that
can influence the two-fault computation.
-/

namespace RestorableShortestPaths.Distributed.Truncated

variable {n L B H f bits : Nat} {s x y : Fin n} {G : Graph (Fin n)}
  {w : Arc (Fin n) → Int} {ρ : Family (Fin n)} {e g : Arc (Fin n)}
  {net : Inputs n} {base : Cell n} {D : Data n} {J : Key (Fin n)}
  {c : Cut (Fin n)} {r : Record n}

def two (e g : Arc (Fin n)) : Key (Fin n) := ⟨⟨e,[g]⟩,[⟨g,[e]⟩]⟩

theorem mem_two : c ∈ (two e g).cuts ↔ c = ⟨e,[g]⟩ ∨ c = ⟨g,[e]⟩ := by
  simp [two,Key.cuts]

theorem two_flip (hc : c ∈ (two e g).cuts) :
    ∃ a, c.lower = [a] ∧ Cut.mk a [c.edge] ∈ (two e g).cuts := by
  rcases mem_two.mp hc with rfl | rfl
  · exact ⟨g,rfl,mem_two.mpr (.inr rfl)⟩
  · exact ⟨e,rfl,mem_two.mpr (.inl rfl)⟩

theorem two_commute (G : Graph (Fin n)) (e g : Arc (Fin n)) :
    G.without [g,e] = G.without [e,g] := by
  ext u v
  simp only [Graph.without_adj,List.forall_mem_cons]
  tauto

theorem two_legal (he : G.adj e.1 e.2) (hg : G.adj g.1 g.2) (hf : 2 ≤ f) :
    (two e g).Legal G f := by
  intro c hc
  rcases mem_two.mp hc with rfl | rfl
  · exact ⟨Valid.cons (Valid.cons (by simp [Valid]) hg) he,hf,rfl⟩
  · exact ⟨Valid.cons (Valid.cons (by simp [Valid]) he) hg,hf,two_commute _ _ _⟩

theorem two_eligible :
    (two e g).Eligible G ρ s x L B ↔ Reach (G.without [e,g]) s x ∧
      Window L (ρ [g] s x) e ∧ Window L (ρ [e] s x) g ∧
      (ρ [e,g] s x).length ≤ (ρ [] s x).length + B := by
  constructor
  · intro h
    exact ⟨h.joined,h.near _ (mem_two.mpr (.inl rfl)),h.near _ (mem_two.mpr (.inr rfl)),h.cap⟩
  · rintro ⟨hj,hl,hr,hc⟩
    refine ⟨hj,?_,hc⟩
    intro c h
    rcases mem_two.mp h with rfl | rfl
    · exact hl
    · exact hr

theorem Window.adj {p : Route (Fin n)} (h : Window H p e) (hp : Walk G s x p) :
    G.adj e.1 e.2 := by
  obtain ⟨a,b,c,rfl,he,_⟩ := h
  exact sameEdge_adj (sameEdge_symm he) (hp.mem_adj (List.mem_append_right a List.mem_cons_self))

def Recorded (G : Graph (Fin n)) (w : Arc (Fin n) → Int) (s : Fin n)
    (H : Nat) (D : Data n) : Prop :=
  ∀ x g r, D x [g] = some r → ∃ p, Walk G s x p ∧ r = record w H p

theorem Base.recorded (h : Base G ρ w s base) (hg : Generates G f w ρ)
    (hn : Incoming G w net) (hf : 1 ≤ f) (hw : FamilyFits G ρ w f bits)
    (H B : Nat) : Recorded G w s H (lowerRows base net s bits H B) := by
  intro x g r he
  have h₀ : Generated G w (ρ []) := hg [] (by simp [Valid]) (Nat.zero_le _)
  rw [lowerRows] at he
  split at he
  · rename_i ht
    obtain ⟨hj,hh⟩ := (h.tested_iff h₀).mp ht
    have ha := hh.adj (h₀.hit hj).shortest.walk
    have hJ := one_legal ha hf
    obtain ⟨hs,rfl⟩ := (h.one_record hg hn ha hf (hw _ hJ.valid hJ.length)).mp he
    exact ⟨_,((hg _ hJ.valid hJ.length).hit hs.joined).shortest.walk.mono (G.without_sub _),rfl⟩
  · obtain ⟨hj,rfl⟩ := (h.record_iff h₀).mp he
    exact ⟨_,(h₀.hit hj).shortest.walk,rfl⟩

theorem Recorded.witness (h : Recorded G w s H D) (hl : L ≤ H)
    (hx : allNear (two e g) D x L = true) (hc : c ∈ (two e g).cuts) :
    ∃ p, Walk G s x p ∧ Window L p c.edge := by
  obtain ⟨a,ha,_⟩ := two_flip hc
  have ht : (query D x L c).isSome = true := List.all_eq_true.mp hx _ hc
  rw [query,ha] at ht
  cases he : D x [a] with
  | none => simp [he] at ht
  | some r =>
    obtain ⟨p,hp,rfl⟩ := h _ _ _ he
    rw [he] at ht
    exact ⟨p,hp,(record_find _ hl).mp ht⟩

theorem Recorded.key (h : Recorded G w s H D) (hl : L ≤ H)
    (hx : allNear (two e g) D x L = true) : G.adj e.1 e.2 ∧ G.adj g.1 g.2 := by
  obtain ⟨_,hp,h₁⟩ := h.witness hl hx (mem_two.mpr (.inl rfl))
  obtain ⟨_,hq,h₂⟩ := h.witness hl hx (mem_two.mpr (.inr rfl))
  exact ⟨h₁.adj hp,h₂.adj hq⟩

theorem Recorded.visible (h : Recorded G w s (stored L B) D) (h₀ : Generated G w (ρ []))
    (hl : H ≤ width L B) (hx : allNear (two e g) D x H = true)
    (hy : y = x ∨ G.adj x y) :
    EqualAt (two e g) D (clean D ρ s (stored L B)) y := by
  intro c hc
  obtain ⟨a,ha,ha'⟩ := two_flip hc
  rw [ha]
  symm
  apply clean_eq
  obtain ⟨p,hp,hh⟩ := h.witness (hl.trans (by unfold stored;omega)) hx ha'
  have ht := (h₀.hit hp.reach).shortest
  have hj : Reach G s y ∧ (ρ [] s y).length ≤ (ρ [] s x).length+1 := by
    rcases hy with rfl | he
    · exact ⟨hp.reach,Nat.le_succ _⟩
    · exact edge_length h₀ hp.reach he
  by_cases hav : Avoids (ρ [] s y) a
  · exact .inl hav
  · exact .inr ((hh.transfer hp ht (h₀.hit hj.1).shortest.walk hj.2 hav).grow
      (by unfold stored;omega))

theorem Recorded.mask (h : Recorded G w s (stored L B) D) (h₀ : Generated G w (ρ []))
    (e g : Arc (Fin n)) : Mask (two e g) G L B D (clean D ρ s (stored L B)) := by
  constructor
  · intro x c r hc he
    obtain ⟨a,ha,_⟩ := two_flip hc
    rw [ha] at he ⊢
    exact (clean_sub he).2
  · exact fun hl hx => h.visible h₀ hl hx (.inl rfl)
  · exact fun hx he => h.visible h₀ (Nat.le_refl _) hx (.inr (G.symm (G.without_sub _ he)))

end RestorableShortestPaths.Distributed.Truncated
