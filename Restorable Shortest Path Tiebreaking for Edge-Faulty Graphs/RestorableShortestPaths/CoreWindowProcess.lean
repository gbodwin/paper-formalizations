import RestorableShortestPaths.CoreWindowBudget

/-!
# Physical programs and their conditional guarantees

The two-failure program uses independently delayed searches. In the
three-failure program the additional stage runs serially within each
phase. Its first pass builds the lower records and its second pass uses
them to recover the two-fault parents. The bound σ may be any public
upper bound on the number of sources, as needed by the spanner reduction.
-/

namespace RestorableShortestPaths.Distributed.Truncated

variable {n σ bits D j L T c r q cap f : Nat} {G : Graph (Fin n)}
  {w : Arc (Fin n) → Int} {ρ : Family (Fin n)}
  {net : Inputs n} {A : State n} {S R Q : Finset (Fin n)}
  {a : Shift (addresses₁ n) q}

def physical₂ (net : Inputs n) (bits j : Nat) (S R : Finset (Fin n)) (L cap : Nat)
    (a : Shift (addresses₁ n) q) : Finset (Arc (Fin n)) :=
  let A := live net bits S j
  let U := run₁ A net bits L (2*L) cap a
  selected (live net bits (S ∪ R) j) ∪ published₁ A U L

def extra (A : State n) (net : Inputs n) (bits σ T : Nat) : Finset (Arc (Fin n)) :=
  let B := 4*T
  let H := stored T B
  let k₁ := capacity₁ σ H B
  let k₂ := capacity₂ σ T B
  let U := run₁ A net bits H B k₁ (plain _)
  let V := run₂ A net bits T B k₁ k₂
  published₂ A U V T

def physical₃ (net : Inputs n) (bits j σ : Nat) (S R Q : Finset (Fin n)) (L T cap : Nat)
    (a : Shift (addresses₁ n) q) : Finset (Arc (Fin n)) :=
  physical₂ net bits j (S ∪ R) Q L cap a ∪ extra (live net bits S j) net bits σ T

def Unblocked (net : Inputs n) (bits j : Nat) (S : Finset (Fin n)) (L cap : Nat)
    (a : Shift (addresses₁ n) q) : Prop :=
  NoOverflow (singles (live net bits S j) net bits L (2*L)) (L+2*L) cap a

theorem physical₂_eq (h : Unblocked net bits j S L cap a) :
    physical₂ net bits j S R L cap a = second net bits j S R L := by
  simp only [physical₂,published₁_eq h,second]

theorem physical₃_eq (hg : Generates G 3 w ρ) (hn : Incoming G w net)
    (hw : FamilyFits G ρ w 3 bits) (hd : Diameter G D)
    (hj : D+S.card ≤ j) (hs : S.card ≤ σ)
    (h : Unblocked net bits j (S ∪ R) L cap a) :
    physical₃ net bits j σ S R Q L T cap a = third net bits j S R Q L T := by
  have hh := exact_rows hg hn hw hd hj
  have h₀ : Generated G w (ρ []) := hg [] (by simp [Valid]) (Nat.zero_le _)
  simp only [physical₃,extra,third,physical₂_eq h,
    published₂_eq (L := T) (serial_one hh h₀ hs) (serial_two hh hg hn (by decide) hw hs)]

def Result (G : Graph (Fin n)) (S : Finset (Fin n)) (f σ a K : Nat)
    (E : Finset (Arc (Fin n))) : Prop :=
  Preserver G (graphOf E) S S f ∧
    (edges (graphOf E)).card ^ a ≤ (K*2^a)^a * n^(2*a-1) * σ

theorem ExactRows.enlarge {S' : Finset (Fin n)} (h : S ⊆ S')
    (hg : Generates G f w ρ) (hn : Incoming G w net) (hw : FamilyFits G ρ w f bits)
    (hd : Diameter G D) (hj : D+S'.card ≤ j) :
    ExactRows G ρ w S (live net bits S j) :=
  exact_rows hg hn hw hd ((Nat.add_le_add_left (Finset.card_le_card h) _).trans hj)


theorem Scale.pad {a : Nat} (h : Scale n σ a r) (hs : S.card ≤ σ) :
    ∃ S' : Finset (Fin n), S ⊆ S' ∧ S'.card = σ :=
  Finset.exists_superset_card_eq hs (by simpa using h.subset)

theorem overlay_card_mono {S' : Finset (Fin n)} (h : S ⊆ S') (k : Nat) :
    (overlay G ρ k S).card ≤ (overlay G ρ k S').card := by
  apply Finset.card_le_card
  rintro ⟨x,y⟩ hx
  obtain ⟨s,hs,hq⟩ := mem_overlay.mp hx
  exact mem_overlay.mpr ⟨s,h hs,hq⟩

theorem hold₂ (hg : Generates G 3 w ρ) (hn : Incoming G w net)
    (hw : FamilyFits G ρ w 3 bits) (hd : Diameter G D) (hr : Restorable G 3 ρ)
    (h : Scale n σ 2 r) (hS : S.card ≤ σ) (hs : R.card*r ≤ 2*n)
    (hj : D+3*units σ 2 r ≤ j) (hit : Hits G ρ 0 L R)
    (ha : Unblocked net bits j S L cap a) :
    Result G S 2 σ 2 edge₂ (physical₂ net bits j S R L cap a) := by
  obtain ⟨S',hsub,rfl⟩ := h.pad hS
  have he := Finset.card_le_card (Finset.union_subset_union_left (t := R) hsub)
  have hj' := (Nat.add_le_add_left (he.trans (h.stage₂ hs)) D).trans hj
  have hh := second_envelope hg hn (by decide) hw hd hj' hit
  obtain ⟨hp,hc⟩ := hh.correct hg (by decide) hr
  rw [physical₂_eq ha]
  exact ⟨hp,h.edges (hc.trans ((Nat.add_le_add (Nat.mul_le_mul_right n he)
    (overlay_card_mono hsub 1)).trans (second_size hg (by decide) h hs)))⟩

theorem hold₃ (hg : Generates G 3 w ρ) (hn : Incoming G w net)
    (hw : FamilyFits G ρ w 3 bits) (hd : Diameter G D) (hr : Restorable G 3 ρ)
    (h : Scale n σ 8 r) (hS : S.card ≤ σ) (hs : R.card*r^2 ≤ 2*n) (hq : Q.card*r ≤ 2*n)
    (hj : D+5*units σ 8 r ≤ j) (hit : Hits G ρ 1 T R) (hit' : Hits G ρ 0 L Q)
    (ha : Unblocked net bits j (S ∪ R) L cap a) :
    Result G S 3 σ 8 edge₃ (physical₃ net bits j σ S R Q L T cap a) := by
  obtain ⟨S',hsub,rfl⟩ := h.pad hS
  have he := Finset.union_subset_union_left (t := R) hsub
  have hq' := Finset.card_le_card (Finset.union_subset_union_left (t := Q) he)
  have hj' := (Nat.add_le_add_left (hq'.trans (h.stage₃_final hs hq)) D).trans hj
  have hh := third_envelope hg hn (by decide) hw hd hj' hit hit'
  obtain ⟨hp,hc⟩ := hh.correct hg (by decide) hr
  have hi : S ⊆ (S ∪ R) ∪ Q := Finset.subset_union_left.trans Finset.subset_union_left
  rw [physical₃_eq hg hn hw hd ((Nat.add_le_add_left (Finset.card_le_card hi) D).trans hj')
    hS ha]
  refine ⟨hp,h.edges (hc.trans (Nat.le_trans ?_ (third_size hg (by decide) h hs hq)))⟩
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right n hq')
    (overlay_card_mono he 1)) (overlay_card_mono hsub 2)

end RestorableShortestPaths.Distributed.Truncated
