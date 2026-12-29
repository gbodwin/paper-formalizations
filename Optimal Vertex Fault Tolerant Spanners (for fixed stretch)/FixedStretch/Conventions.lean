import FixedStretch.Families

namespace FixedStretch
open SimpleGraph VFTSpanners Finset
open scoped ENNReal
attribute [local instance] Classical.propDecidable
variable {V : Type*} [DecidableEq V]

/-- Input-edge restriction for failures. -/
def InputBound [Fintype V] (G : SimpleGraph V) (m : Mode) (s f : ℕ) : Prop :=
  ∀ (encode : SimpleGraph V → List Bool) (read : Decoder V),
    (∀ H ≤ G, ∀ a b D, Legal H m f D →
      dist H unitW D a b ≤ read (encode H) a b D ∧
      read (encode H) a b D ≤ (s : ℝ≥0∞)*dist H unitW D a b) →
    ∃ H ≤ G, G.edgeFinset.card ≤ (encode H).length

variable {G : SimpleGraph V} {s f k : ℕ}

theorem vertex_input [Fintype V] (h : SubgraphBound G .vertex s f) : InputBound G .vertex s f :=
  fun encode read ok => h encode read ok

theorem zero_to_input [Fintype V] (h : SubgraphBound G .edge s 0) (f : ℕ) :
    InputBound G .edge s f := by
  intro encode read ok
  apply h encode read
  intro H hH a b D hD
  obtain ⟨hn,hl,_⟩ := hD
  have he : D.links = ∅ := card_eq_zero.mp (by omega)
  exact ok H hH a b D ⟨hn,by omega,by simp [he]⟩

theorem high_critical (hg : HighGirth G (2*k)) (hk : 1 ≤ k) :
    Critical G .edge 0 (2*k-1) := by
  intro a b hab
  refine ⟨⟨∅,∅⟩,⟨rfl,by simp,by simp⟩,by simp,by simp,by simp,?_⟩
  intro p hl _ _
  have h : p.bypass = hab.toWalk :=
    hg.short_paths_unique p.bypass_isPath hab.isPath_toWalk (by
      have := p.length_bypass_le_length
      simp only [Adj.toWalk,Walk.length_cons,Walk.length_nil]
      omega)
  exact p.edges_bypass_subset_edges (by simp [h])

/-- The fixed-f (nonuniform) reading of Theorem 5 under fully input-legal
edge failures on unweighted graphs. The displayed constant depends on f. -/
theorem theorem5_fixed (k f : ℕ) (hk : 1 ≤ k) (hf : 1 ≤ f) (girth : GirthFamily k) :
    ∃ C : ℕ, 0 < C ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ G : SimpleGraph (Fin n),
      Large (scale .edge k) k f C n G.edgeFinset.card ∧ InputBound G .edge (2*k-1) f := by
  obtain ⟨C,hC,h⟩ := girth
  refine ⟨f^(k-1)*C^scale .edge k,by positivity,?_⟩
  intro N
  obtain ⟨n,hn,G,hg,hc⟩ := h N
  refine ⟨n,hn,G,?_,zero_to_input (high_critical hg hk).subgraph_bound f⟩
  have ht := Nat.mul_le_mul_left (f^(k-1)) (Nat.pow_le_pow_left hc (scale .edge k))
  rw [mul_pow,← pow_mul,← pow_mul,← mul_assoc] at ht
  exact ht

/-- In undirected graphs the out-and-back walk enforces the sign condition
exactly on the edges in the input. -/
def NoNegativeClosedWalk (G : SimpleGraph V) (w : Sym2 V → ℝ) : Prop :=
  ∀ a (p : G.Walk a a), 0 ≤ walkWeight w p

omit [DecidableEq V] in
theorem nonneg_edges {w : Sym2 V → ℝ} (h : NoNegativeClosedWalk G w) :
    ∀ e ∈ G.edgeSet, 0 ≤ w e := by
  intro e
  induction e with | _ a b =>
    intro he
    have hab := (mem_edgeSet _).mp he
    have hh := h a (.cons hab hab.symm.toWalk)
    simp only [Adj.toWalk,walkWeight_cons,walkWeight_nil,add_zero,
      show s(b,a) = s(a,b) from Sym2.eq_swap] at hh
    linarith

noncomputable def extendW (G : SimpleGraph V) (w : Sym2 V → ℝ) (e : Sym2 V) : ℝ :=
  if e ∈ G.edgeSet then w e else 0

theorem same_distance {H : SimpleGraph V} (h : H ≤ G) (w : Sym2 V → ℝ)
    (F : Finset V) (a b : V) :
    faultDistance H (extendW G w) F a b = faultDistance H w F a b := by
  unfold faultDistance
  apply iInf_congr
  intro p
  have he : p.val.edges.map (extendW G w) = p.val.edges.map w := by
    apply List.map_congr_left
    intro d hd
    simp [extendW,edgeSet_mono h (p.val.edges_subset_edgeSet hd)]
  simp only [walkWeight,he]

theorem theorem1_closed [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ) (k f : ℕ)
    (hk : 1 ≤ k) (hf : 1 ≤ f) (hw : NoNegativeClosedWalk G w) :
    let A := greedyOutput G (extendW G w) (2*k-1) f
    let B := output G (extendW G w) (2*k-1) f
    let M := 72^k*(Fintype.card V)^(k+1)*f^(k-1)
    VFT G A w (2*k-1) f ∧ A.edgeFinset.card^k ≤ M ∧
    EFT G B w (2*k-1) f ∧ B.edgeFinset.card^k ≤ M := by
  have hn : ∀ e, 0 ≤ extendW G w e := by
    intro e
    unfold extendW
    split
    · exact nonneg_edges hw e (by assumption)
    · exact le_rfl
  obtain ⟨⟨ha,hv⟩,hc,⟨hb,he⟩,hd⟩ := theorem1 G _ k f hk hf hn
  refine ⟨⟨ha,?_⟩,hc,⟨hb,?_⟩,hd⟩
  · intro F hF a b
    rw [← same_distance ha,← same_distance (le_refl G)]
    exact hv F hF a b
  · intro F hF a b
    rw [← same_distance ((deleteEdges_le _).trans hb),← same_distance (G.deleteEdges_le _)]
    exact he F hF a b

end FixedStretch
