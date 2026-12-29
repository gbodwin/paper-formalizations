import UniqueShortestPaths.Alternative

/-! The flow characterization. The cycle block uses the loopless complete graph of
Lemma 3.7. See the review notes for the zero-row diagnostic. -/
noncomputable section
namespace UniqueShortestPaths
open scoped Classical
open Finset
variable {V I : Type*}

def Competes (p q : Path V) :=
  q.source = p.source ∧ q.target = p.target ∧ q.Simple ∧ q ≠ p

abbrev Choices (P : I → Path V) := {x : I × Path V // Competes (P x.1) x.2}
abbrev Rows (P : I → Path V) := Choices P ⊕ {c : Path V // c.Circuit}

instance finite_choices [Fintype V] [Fintype I] (P : I → Path V) : Finite (Choices P) :=
  Finite.of_injective (fun x => (x.val.1, (⟨x.val.2,x.property.2.2.1⟩ : {p : Path V // p.Simple})))
    (by
      intro x y h
      obtain ⟨h1,h2⟩ := Prod.mk.inj h
      exact Subtype.ext (Prod.ext h1 (congrArg Subtype.val h2)))

instance rowFintype [Fintype V] [Fintype I] (P : I → Path V) : Fintype (Rows P) :=
  Fintype.ofFinite _

def matrix (P : I → Path V) : Rows P → Vector V
  | .inl x => x.val.2.flow - (P x.val.1).flow
  | .inr c => c.val.flow

variable {P : I → Path V}

theorem outside {p q : Path V} (h : ¬ q.Uses p.flow) :
    ∃ e, p.flow e = 0 ∧ 0 < q.flow e := by
  unfold Path.Uses at h
  push Not at h
  obtain ⟨e,he,hn⟩ := h
  exact ⟨e,le_antisymm hn (p.nonneg e),he⟩

variable [Fintype V] [Fintype I]

theorem certificate_not_rigid (i₀ : I) (hs : ∀ i, (P i).Simple)
    (h : Certificate (matrix P)) : ¬ Rigid (multiflow P) := by
  let k : Rows P → I := Sum.elim (fun x => x.val.1) (fun _ => i₀)
  refine reroute k ?_ ?_ ?_ h
  · rintro (x|c)
    · obtain ⟨h1,h2,_⟩ := x.property
      simp [matrix,h1,h2]
    · obtain ⟨c,hc⟩ := c
      obtain ⟨a,q,rfl,_,ht,_⟩ := hc
      simp [matrix,Path.target,Path.source,ht]
  · rintro (x|c)
    · simpa [matrix,k] using x.val.2.nonneg
    · exact fun e => add_nonneg ((P i₀).nonneg e) (c.val.nonneg e)
  · rintro (x|c)
    · obtain ⟨h1,h2,h3,h4⟩ := x.property
      obtain ⟨e,he,hp⟩ := outside (p := P x.val.1) (q := x.val.2)
        (fun hu => h4 (Path.eq_of_uses (hs _) (Path.simple_proper h3) h1 h2 hu))
      exact ⟨e,he,by simpa [matrix,he] using hp⟩
    · exact outside (Path.no_circuit (hs i₀) c.property)

omit [Fintype I] in
theorem walk_flow (q : Path V) :
    IsFlow q.source q.target 1 q.flow := ⟨zero_le_one,q.nonneg,by simp⟩

omit [Fintype I] in
/-- The sufficient direction of Lemma 3.7, including all nonsimple competitors. -/
theorem feasible_strong (hs : ∀ i, (P i).Simple) (h : StrictlyFeasible (matrix P)) :
    Strong P := by
  obtain ⟨w,hw⟩ := h
  refine ⟨Set.univ,w,fun i => ⟨⟨Path.simple_proper (hs i),fun _ _ => Set.mem_univ _⟩,?_⟩⟩
  intro q hq h1 h2 hn
  have hf := walk_flow q
  rw [h1,h2] at hf
  have hh := minimal_of_pieces (P := P) (w := w) (E := Set.univ) i
    (fun {b p} hp _ => by
      rcases hp with ⟨rfl,hs',ht',hp'⟩ | ⟨rfl,hc⟩
      · by_cases he : p = P i
        · left; simp [he]
        · right
          have hl := hw (.inl ⟨(i,p),hs',ht',hp',he⟩)
          simpa [matrix,sub_dotProduct] using hl
      · right
        simpa [matrix] using hw (.inr ⟨p,hc⟩))
    (decompose hf) (fun _ _ => Set.mem_univ _)
  simp only [one_smul, one_mul] at hh
  rcases hh with he|hl
  · exact False.elim (hn (Path.eq_of_uses (hs i) hq.1 h1 h2 (fun e h' => by rwa [← he])))
  simpa [Path.cost_flow] using hl

theorem rigid_implies_strong (i₀ : I) (hs : ∀ i, (P i).Simple)
    (h : Rigid (multiflow P)) : Strong P :=
  feasible_strong hs ((gordan _).mpr (fun hc => certificate_not_rigid i₀ hs hc h))

/-- Theorem 3.5. The indices enumerate the paths of the finite system.
The proof works without assuming that the enumeration is injective. -/
theorem theorem_3_5 (P : I → Path V) (hs : ∀ i, (P i).Simple) (hk : 2 ≤ Fintype.card I) :
    Strong P ↔ Rigid (multiflow P) := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  exact ⟨strong_implies_rigid,rigid_implies_strong i hs⟩

end UniqueShortestPaths
