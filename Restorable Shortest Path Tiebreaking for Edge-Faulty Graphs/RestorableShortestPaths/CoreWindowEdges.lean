import RestorableShortestPaths.CoreDualReports

/-!
# From local publications to overlay inclusions

The node need not consult a global source list. A nonexistent source has
no base entry and can never produce a report. The two directed edge sets
can therefore be read from local rows indexed by the identifier domain.
-/

namespace RestorableShortestPaths.Distributed.Truncated

variable {n L B H f bits : Nat} {s x y : Fin n} {G : Graph (Fin n)}
  {w : Arc (Fin n) → Int} {ρ : Family (Fin n)} {e g : Arc (Fin n)}
  {net : Inputs n} {A : State n} {S : Finset (Fin n)}

def row (A : State n) (s : Fin n) : Cell n := fun x => A x s

def oneEdges (A : State n) (net : Inputs n) (bits L : Nat) : Finset (Arc (Fin n)) :=
  Finset.univ.filter fun a => ∃ s e,
    (oneReport (row A s) net s e bits L (2*L) a.2).bind Label.parent = some a.1

def twoEdges (A : State n) (net : Inputs n) (bits L : Nat) : Finset (Arc (Fin n)) :=
  Finset.univ.filter fun a => ∃ s e g,
    (twoReport (row A s) net s e g bits L (4*L) a.2).bind Label.parent = some a.1

theorem mem_oneEdges : (y,x) ∈ oneEdges A net bits L ↔
    ∃ s e, (oneReport (row A s) net s e bits L (2*L) x).bind Label.parent = some y := by
  simp only [oneEdges,Finset.mem_filter,Finset.mem_univ,true_and]

theorem mem_twoEdges : (y,x) ∈ twoEdges A net bits L ↔
    ∃ s e g, (twoReport (row A s) net s e g bits L (4*L) x).bind Label.parent = some y := by
  simp only [twoEdges,Finset.mem_filter,Finset.mem_univ,true_and]

def ExactRows (G : Graph (Fin n)) (ρ : Family (Fin n)) (w : Arc (Fin n) → Int)
    (S : Finset (Fin n)) (A : State n) : Prop := A = reference G w (ρ []) S

theorem ExactRows.base (h : ExactRows G ρ w S A) (hs : s ∈ S) :
    Base G ρ w s (row A s) := by
  unfold ExactRows at h
  subst A
  exact ⟨fun _ hx => reference_hit hs hx _ _,fun hh => (reference_iff.mp hh).2.1⟩

theorem ExactRows.source (h : ExactRows G ρ w S A) {a : Label n}
    (ha : row A s x = some a) : s ∈ S := by
  unfold ExactRows at h
  rw [row,h] at ha
  exact (reference_iff.mp ha).1

theorem ExactRows.one_upper (h : ExactRows G ρ w S A) (hg : Generates G f w ρ)
    (hn : Incoming G w net) (hf : 1 ≤ f) (hw : FamilyFits G ρ w f bits) :
    oneEdges A net bits L ⊆ overlay G ρ 1 S := by
  rintro ⟨y,x⟩ hm
  obtain ⟨s,e,he⟩ := mem_oneEdges.mp hm
  obtain ⟨a,ha,hp⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨_,hb,_⟩ := report_iff.mp ha
  have hs := h.source hb
  obtain ⟨he,hh,rfl⟩ := ((h.base hs).one_all hg hn hf hw).mp ha
  have hJ := one_legal he hf
  have ht := ((hg _ hJ.valid hJ.length).hit hh.joined).shortest
  exact mem_overlay.mpr ⟨s,hs,[e],hJ.valid,Nat.le_refl _,hh.joined,(parent_iff ht.walk).mp hp⟩

theorem ExactRows.two_upper (h : ExactRows G ρ w S A) (hg : Generates G f w ρ)
    (hn : Incoming G w net) (hf : 2 ≤ f) (hw : FamilyFits G ρ w f bits) :
    twoEdges A net bits L ⊆ overlay G ρ 2 S := by
  rintro ⟨y,x⟩ hm
  obtain ⟨s,e,g,he⟩ := mem_twoEdges.mp hm
  obtain ⟨a,ha,hp⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨_,hb,_⟩ := report_iff.mp ha
  have hs := h.source hb
  obtain ⟨he,hg',hh,rfl⟩ := ((h.base hs).two_all hg hn hf hw).mp ha
  have hJ := two_legal he hg' hf
  have ht := ((hg _ hJ.valid hJ.length).hit hh.joined).shortest
  exact mem_overlay.mpr ⟨s,hs,[e,g],hJ.valid,Nat.le_refl _,hh.joined,(parent_iff ht.walk).mp hp⟩

theorem ExactRows.one_lower (h : ExactRows G ρ w S A) (hg : Generates G f w ρ)
    (hn : Incoming G w net) (hf : 1 ≤ f) (hw : FamilyFits G ρ w f bits) :
    localEdges G ρ 0 L S ⊆ oneEdges A net bits L := by
  rintro ⟨y,x⟩ hm
  obtain ⟨s,hs,F,hl,hc,hp⟩ := mem_localEdges.mp hm
  obtain ⟨e,rfl⟩ := List.length_eq_one_iff.mp hl
  have he := hc.valid e List.mem_cons_self
  have hJ := one_legal he hf
  have ht := ((hg _ hJ.valid hJ.length).hit hc.joined).shortest
  have hn' := hc.near e [] hc.valid rfl rfl
  have hq : (one e).Eligible G ρ s x L (2*L) :=
    one_eligible.mpr ⟨hc.joined,hn',by simpa using hc.cap⟩
  exact mem_oneEdges.mpr ⟨s,e,Option.bind_eq_some_iff.mpr
    ⟨_,((h.base hs).one_all hg hn hf hw).mpr ⟨he,hq,rfl⟩,(parent_iff ht.walk).mpr hp⟩⟩

theorem ExactRows.two_lower (h : ExactRows G ρ w S A) (hg : Generates G f w ρ)
    (hn : Incoming G w net) (hf : 2 ≤ f) (hw : FamilyFits G ρ w f bits) :
    localEdges G ρ 1 L S ⊆ twoEdges A net bits L := by
  rintro ⟨y,x⟩ hm
  obtain ⟨s,hs,F,hl,hc,hp⟩ := mem_localEdges.mp hm
  cases F with
  | nil => contradiction
  | cons e F =>
  obtain ⟨g,rfl⟩ := List.length_eq_one_iff.mp (Nat.succ.inj hl)
  have he := hc.valid e List.mem_cons_self
  have hg' := hc.valid.tail g List.mem_cons_self
  have hJ := two_legal he hg' hf
  have ht := ((hg _ hJ.valid hJ.length).hit hc.joined).shortest
  have hn' := hc.near e [g] hc.valid rfl rfl
  have hn'' := hc.near g [e] (two_legal hg' he hf).valid rfl (two_commute _ _ _)
  have hq : (two e g).Eligible G ρ s x L (4*L) := by
    refine two_eligible.mpr ⟨hc.joined,hn',hn'',?_⟩
    have hh := hc.cap
    simp only [List.length_cons,List.length_nil] at hh
    omega
  exact mem_twoEdges.mpr ⟨s,e,g,Option.bind_eq_some_iff.mpr
    ⟨_,((h.base hs).two_all hg hn hf hw).mpr ⟨he,hg',hq,rfl⟩,(parent_iff ht.walk).mpr hp⟩⟩

end RestorableShortestPaths.Distributed.Truncated
