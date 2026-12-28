import RestorableShortestPaths.CoreWindowEdges

/-!
# Distributed edge sets for two and three tolerated failures

The only sampling conditions are the support hits. The actual output
contains the entire sourcewise overlay and lies in the union of the
smaller and larger overlays. An extra failure follows from restoration.
The integer M accounts for all stored arcs, before symmetrization.
-/

namespace RestorableShortestPaths.Distributed.Truncated

variable {n f k bits D j L T M : Nat} {G : Graph (Fin n)}
  {w : Arc (Fin n) → Int} {ρ : Family (Fin n)}
  {net : Inputs n} {S R Q : Finset (Fin n)} {A U : Finset (Arc (Fin n))}

structure Envelope (G : Graph (Fin n)) (ρ : Family (Fin n)) (k : Nat)
    (S : Finset (Fin n)) (A : Finset (Arc (Fin n))) (M : Nat) : Prop where
  includes : overlay G ρ k S ⊆ A
  sub : Subgraph (graphOf A) G
  count : A.card ≤ M

theorem Envelope.step (h : Envelope G ρ k (S ∪ R) A M)
    (hg : Generates G f w ρ) (hf : k+1 ≤ f) (hit : Hits G ρ k L R)
    (hl : localEdges G ρ k L S ⊆ U) (hu : U ⊆ overlay G ρ (k+1) S) :
    Envelope G ρ (k+1) S (A ∪ U) (M + (overlay G ρ (k+1) S).card) := by
  have hr := hg.rpts.lower hf
  have hs := split_overlay (S := S) hr (hg.stable.lower hf)
    (hg.setIndexed.lower hf) (hg.consistent.lower hf) hit
  exact ⟨hs.trans (Finset.union_subset_union h.includes hl),
    graphOf_union h.sub (Subgraph.trans (overlay_sub hr S) (graphOf_mono hu)),
    (Finset.card_union_le _ _).trans (Nat.add_le_add h.count (Finset.card_le_card hu))⟩

theorem Envelope.correct (h : Envelope G ρ k S A M) (hg : Generates G f w ρ)
    (hf : k+1 ≤ f) (hr : Restorable G f ρ) :
    Preserver G (graphOf A) S S (k+1) ∧ (edges (graphOf A)).card ≤ M := by
  have ht := hg.rpts.lower hf
  have hh : Restorable G (k+1) ρ := fun F hv hl => hr F hv (hl.trans_le hf)
  have hs (s : Fin n) (hm : s ∈ S) : Stores G (graphOf A) ρ k s :=
    (overlay_stores (ht.lower (Nat.le_succ _))
      (hg.consistent.lower ((Nat.le_succ k).trans hf)) hm).mono (graphOf_mono h.includes)
  exact ⟨⟨h.sub,fun _ hv hl s h₁ t h₂ => (hs s h₁).distance_eq (hs t h₂)
    h.sub ht hh hv hl⟩,(graphOf_count A).trans h.count⟩

def second (net : Inputs n) (bits j : Nat) (S R : Finset (Fin n)) (L : Nat) :=
  selected (live net bits (S ∪ R) j) ∪ oneEdges (live net bits S j) net bits L

def third (net : Inputs n) (bits j : Nat) (S R Q : Finset (Fin n)) (L T : Nat) :=
  second net bits j (S ∪ R) Q L ∪ twoEdges (live net bits S j) net bits T

theorem exact_rows (hg : Generates G f w ρ) (hn : Incoming G w net)
    (hw : FamilyFits G ρ w f bits) (hd : Diameter G D) (hj : D+S.card ≤ j) :
    ExactRows G ρ w S (live net bits S j) := by
  have hv : Valid G [] := by simp [Valid]
  rw [ExactRows,live_eq,run_exact (G := G) (hg [] hv (Nat.zero_le _)) hn
    (hw [] hv (Nat.zero_le _)) hd S (by omega)]

theorem zero_envelope (hg : Generates G f w ρ) (hn : Incoming G w net)
    (hw : FamilyFits G ρ w f bits) (hd : Diameter G D) (hj : D+S.card ≤ j) :
    Envelope G ρ 0 S (selected (live net bits S j)) (S.card*n) := by
  have h := exact_rows hg hn hw hd hj
  unfold ExactRows at h
  rw [h,selected_reference (G := G) (ρ := ρ) (hg [] (by simp [Valid]) (Nat.zero_le _))]
  exact ⟨Finset.Subset.refl _,overlay_sub (hg.rpts.lower (Nat.zero_le _)) _,count_zero _ _ _⟩

theorem second_envelope (hg : Generates G f w ρ) (hn : Incoming G w net)
    (hf : 1 ≤ f) (hw : FamilyFits G ρ w f bits) (hd : Diameter G D)
    (hj : D+(S ∪ R).card ≤ j) (hit : Hits G ρ 0 L R) :
    Envelope G ρ 1 S (second net bits j S R L)
      ((S ∪ R).card*n + (overlay G ρ 1 S).card) := by
  have ha := exact_rows hg hn hw hd
    ((Nat.add_le_add_left (Finset.card_le_card (Finset.subset_union_left (s₁ := S) (s₂ := R))) D).trans hj)
  exact (zero_envelope hg hn hw hd hj).step hg hf hit (ha.one_lower hg hn hf hw)
    (ha.one_upper hg hn hf hw)

theorem third_envelope (hg : Generates G f w ρ) (hn : Incoming G w net)
    (hf : 2 ≤ f) (hw : FamilyFits G ρ w f bits) (hd : Diameter G D)
    (hj : D+((S ∪ R) ∪ Q).card ≤ j) (hit : Hits G ρ 1 T R) (hit' : Hits G ρ 0 L Q) :
    Envelope G ρ 2 S (third net bits j S R Q L T)
      (((S ∪ R) ∪ Q).card*n + (overlay G ρ 1 (S ∪ R)).card + (overlay G ρ 2 S).card) := by
  have hs : S ⊆ (S ∪ R) ∪ Q := Finset.subset_union_left.trans Finset.subset_union_left
  have ha := exact_rows hg hn hw hd ((Nat.add_le_add_left (Finset.card_le_card hs) D).trans hj)
  exact (second_envelope hg hn (by omega) hw hd hj hit').step hg hf hit (ha.two_lower hg hn hf hw)
    (ha.two_upper hg hn hf hw)

/-- Once the final bit on each active port has been sent, each endpoint
can decide whether the undirected edge is part of the output. -/
def sendsBit (A : Finset (Arc (Fin n))) (x y : Fin n) : Bool := decide ((y,x) ∈ A)

theorem reported_both (A : Finset (Arc (Fin n))) (x y : Fin n) :
    (graphOf A).adj x y ↔
      x ≠ y ∧ (sendsBit A y x = true ∨ sendsBit A x y = true) := by
  simp [graphOf,sendsBit]

end RestorableShortestPaths.Distributed.Truncated
