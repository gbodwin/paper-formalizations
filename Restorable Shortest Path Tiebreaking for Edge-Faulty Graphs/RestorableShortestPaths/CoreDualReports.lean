import RestorableShortestPaths.CoreDualKeys

/-!
# Exact bounded reports from one or two failures

The local programs can be indexed by all vertex identifiers. Even keys
that name nonexistent edges cannot cause an erroneous report. The only
initial graph data used in the search are the weighted incoming ports
and the verified base rows.
-/

namespace RestorableShortestPaths.Distributed.Truncated

variable {n L B H f bits : Nat} {s x y : Fin n} {G : Graph (Fin n)}
  {w : Arc (Fin n) → Int} {ρ : Family (Fin n)} {e g : Arc (Fin n)}
  {net : Inputs n} {base : Cell n} {D : Data n} {a : Label n}

theorem RowSpec.accurate (h : RowSpec G ρ w s (stored L B) B D)
    (hJ : (two e g).Legal G f) (hr : RPTS G f ρ) :
    Accurate (two e g) G ρ w s L B (clean D ρ s (stored L B)) := by
  constructor
  · intro c x r hc he
    obtain ⟨b,hb,hb'⟩ := two_flip hc
    have hv : G.adj b.1 b.2 := (hJ _ hb').1 _ List.mem_cons_self
    rw [hb] at he ⊢
    obtain ⟨ha,hh⟩ := clean_sub he
    obtain ⟨hj,_,heq⟩ := (h.valid hv ha).mp hh
    exact ⟨hj,heq⟩
  · intro c x hc hx
    obtain ⟨b,hb,hb'⟩ := two_flip hc
    have hv : G.adj b.1 b.2 := (hJ _ hb').1 _ List.mem_cons_self
    have ha : Available ρ s x (stored L B) b := by
      by_cases hh : Avoids (ρ [] s x) b
      · exact .inl hh
      · exact .inr ((hx.window hJ hr hb' (K := []) (by simp [Valid]) (Nat.zero_le _)
          (G.without_sub _) hh).grow (by unfold stored width; omega))
    have hj := hx.1.mono (hJ.sub hc)
    have hl := hx.lower_cap hJ hr hc
    rw [hb] at hj hl ⊢
    rw [clean_eq ha]
    exact (h.valid hv ha).mpr ⟨hj,hl,rfl⟩

def twoReport (base : Cell n) (net : Inputs n) (s : Fin n) (e g : Arc (Fin n))
    (bits L B : Nat) (x : Fin n) :=
  report (two e g) (lowerRows base net s bits (stored L B) B) net base s bits L B x

theorem Base.two_iff (h : Base G ρ w s base) (hg : Generates G f w ρ)
    (hn : Incoming G w net) (hJ : (two e g).Legal G f)
    (hw : FamilyFits G ρ w f bits) :
    twoReport base net s e g bits L B x = some a ↔
      (two e g).Eligible G ρ s x L B ∧ a = label w (ρ [e,g] s x) := by
  have h₂ : 2 ≤ f := hJ.length
  have h₀ : Generated G w (ρ []) := hg [] (by simp [Valid]) (Nat.zero_le _)
  have hh := h.recorded hg hn (by omega) hw (stored L B) B
  have ha := h.rows hg hn (by omega) hw (stored L B) B
  rw [twoReport,(hh.mask h₀ e g).report_eq hn]
  exact (ha.accurate hJ hg.rpts).report_iff hJ hg hn (hw _ hJ.valid hJ.length) h.ok

theorem Base.one_all (h : Base G ρ w s base) (hg : Generates G f w ρ)
    (hn : Incoming G w net) (hf : 1 ≤ f) (hw : FamilyFits G ρ w f bits) :
    oneReport base net s e bits L B x = some a ↔
      G.adj e.1 e.2 ∧ (one e).Eligible G ρ s x L B ∧ a = label w (ρ [e] s x) := by
  by_cases he : G.adj e.1 e.2
  · rw [and_iff_right he]
    exact h.one_iff hg hn he hf (hw _ (one_legal he hf).valid hf)
  rw [iff_false_intro (show ¬ (G.adj e.1 e.2 ∧ _ ∧ _) from fun hh => he hh.1)]
  apply iff_false_intro
  intro ha
  have h₀ : Generated G w (ρ []) := hg [] (by simp [Valid]) (Nat.zero_le _)
  obtain ⟨r,hb,_,hh,_⟩ := report_iff.mp ha
  have ht := (h.accurate h₀ e L B).near (by unfold stored width;omega) hh (one e).first_mem
  exact he (ht.adj (h₀.hit (h.valid hb)).shortest.walk)

theorem Base.two_all (h : Base G ρ w s base) (hg : Generates G f w ρ)
    (hn : Incoming G w net) (hf : 2 ≤ f) (hw : FamilyFits G ρ w f bits) :
    twoReport base net s e g bits L B x = some a ↔
      G.adj e.1 e.2 ∧ G.adj g.1 g.2 ∧ (two e g).Eligible G ρ s x L B ∧
        a = label w (ρ [e,g] s x) := by
  constructor
  · intro ha
    obtain ⟨_,_,_,hh,_⟩ := report_iff.mp ha
    have hs := h.recorded hg hn (by omega) hw (stored L B) B
    obtain ⟨he,hg'⟩ := hs.key (by unfold stored width; omega) hh
    exact ⟨he,hg',(h.two_iff hg hn (two_legal he hg' hf) hw).mp ha⟩
  · rintro ⟨he,hg',hh⟩
    exact (h.two_iff hg hn (two_legal he hg' hf) hw).mpr hh

end RestorableShortestPaths.Distributed.Truncated
