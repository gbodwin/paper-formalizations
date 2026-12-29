import EpicFail.Boundary
namespace EpicFail.Odd
variable {V : Type*} [DecidableEq V] {H J G : Edges V} {d : ℕ}

/-- Delete an active vertex with degree at most d until no such vertex
remains. Isolated vertices cannot change edge survival. -/
inductive Peel (d : ℕ) : Edges V → Edges V → Prop where
  | stop {E} : Dense E d → Peel d E E
  | step {E K} (x : V) : x ∈ vertices E → (incident E x).card ≤ d →
      Peel d (E \ incident E x) K → Peel d E K

theorem peel_exists (H : Edges V) (d : ℕ) : ∃ J, Peel d H J := by
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    by_cases h : Dense H d
    · exact ⟨_,.stop h⟩
    unfold Dense at h
    push Not at h
    obtain ⟨x,hx,le⟩ := h
    obtain ⟨e,he,hxe⟩ := Finset.mem_biUnion.mp hx
    have ne : H \ incident H x ≠ H := by
      intro eq
      have hm : e ∈ H \ incident H x := by rw [eq]; exact he
      exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_filter.mpr ⟨he,Sym2.mem_toFinset.mp hxe⟩)
    obtain ⟨J,p⟩ := ih _ (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset,ne⟩)
    exact ⟨J,.step x hx le p⟩

theorem Peel.greatest (p : Peel d H J) :
    J ⊆ H ∧ Dense J d ∧ ∀ G ⊆ H, Dense G d → G ⊆ J := by
  induction p with
  | stop h => exact ⟨Finset.Subset.refl _,h,fun _ sub _ => sub⟩
  | @step E K x _ low _ ih =>
    refine ⟨ih.1.trans Finset.sdiff_subset,ih.2.1,?_⟩
    intro G sub dense
    refine ih.2.2 G (fun a ha => Finset.mem_sdiff.mpr ⟨sub ha,?_⟩) dense
    intro hm
    have active : x ∈ vertices G := Finset.mem_biUnion.mpr
      ⟨a,ha,Sym2.mem_toFinset.mpr (Finset.mem_filter.mp hm).2⟩
    have mono : incident G x ⊆ incident E x := Finset.filter_subset_filter _ sub
    exact (dense x active).not_ge ((Finset.card_le_card mono).trans low)

theorem Peel.unique (p : Peel d H J) (q : Peel d H G) : J = G :=
  Finset.Subset.antisymm (q.greatest.2.2 _ p.greatest.1 p.greatest.2.1)
    (p.greatest.2.2 _ q.greatest.1 q.greatest.2.1)

def prefixAt (H : Edges V) (r : Sym2 V → ℕ) (e : Sym2 V) :=
  H.filter fun a => r a ≤ r e

theorem survives (r : Sym2 V → ℕ) (e : Sym2 V) (p : Peel d (prefixAt H r e) J) :
    Core H r d e ↔ e ∈ J := by
  obtain ⟨sub,good,largest⟩ := p.greatest
  constructor
  · rintro ⟨K,hs,he,le,dense⟩
    exact largest K (fun a ha => Finset.mem_filter.mpr ⟨hs ha,le a ha⟩) dense he
  · intro he
    exact ⟨J,sub.trans (Finset.filter_subset _ _),he,fun a ha => (Finset.mem_filter.mp (sub ha)).2,good⟩

theorem iterative_half [Fintype V] (r : Sym2 V → ℕ)
    (hd : 2*Fintype.card V*d ≤ H.card) (out : Sym2 V → Edges V)
    (runs : ∀ e ∈ H, Peel d (prefixAt H r e) (out e)) :
    H.card ≤ 2*(H.filter fun e => e ∈ out e).card := by
  classical
  have eq : H.filter (fun e => e ∈ out e) = cores H r d := by
    apply Finset.filter_congr
    exact fun e he => (survives r e (runs e he)).symm
  rw [eq]
  exact core_half _ hd

end EpicFail.Odd
