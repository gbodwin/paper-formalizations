import VFTSpanners.Corollary

/-! Algorithm 1, Theorems 1 and 6. The size proof uses vertex blocking and
the Moore bound, replacing the walk pruning argument of Appendices A and B. -/
namespace FixedStretch
open VFTSpanners SimpleGraph Finset
open scoped ENNReal
attribute [local instance] Classical.propDecidable
variable {V : Type*} [DecidableEq V]

def Protected (H : SimpleGraph V) (w : Sym2 V → ℝ) (s f : ℕ) (e : Sym2 V) : Prop :=
  ∀ F : Finset (Sym2 V), F.card ≤ f → e ∉ F → Covered (H.deleteEdges F) w s 0 e

theorem protected_iff [Fintype V] (H : SimpleGraph V) (w : Sym2 V → ℝ) (s f : ℕ)
    (e : Sym2 V) (hw : ∀ d, 0 ≤ w d) :
    Protected H w s f e ↔ ∀ F : Finset (Sym2 V), F.card ≤ f → e ∉ F →
      ∀ u v, s(u,v) = e →
        faultDistance (H.deleteEdges F) w ∅ u v ≤ ENNReal.ofReal ((s : ℝ)*w e) := by
  simp [Protected, covered_iff_distance _ _ hw]

omit [DecidableEq V] in
private theorem outside (e d : Sym2 V) (hne : d ≠ e) (hd : ¬ d.IsDiag) :
    ∃ x, x ∈ d ∧ x ∉ e := by
  induction d with | _ a b =>
  induction e with | _ u v =>
  change a ≠ b at hd
  by_cases ha : a ∈ s(u,v)
  · by_cases hb : b ∈ s(u,v)
    · simp only [Sym2.mem_iff] at ha hb
      rcases ha with rfl|rfl <;> rcases hb with h|h <;> subst_vars <;>
        simp_all
    · exact ⟨b, by simp, hb⟩
  · exact ⟨a, by simp, ha⟩

omit [DecidableEq V] in
private theorem endpoint {G : SimpleGraph V} {a b : V} (p : G.Walk a b)
    {d : Sym2 V} (hd : d ∈ p.edges) (x : V) (hx : x ∈ d) : x ∈ p.support := by
  induction p with
  | nil => simp at hd
  | @cons u v z h p ih =>
    simp only [Walk.edges_cons, List.mem_cons] at hd
    rcases hd with rfl|hd
    · rcases Sym2.mem_iff.mp hx with rfl|rfl <;> simp [p.start_mem_support]
    · exact List.mem_cons_of_mem _ (ih hd)

/-- One endpoint per failed old edge suffices to prevent it being used.
The candidate edge is still live, so the endpoint can avoid both terminals. -/
theorem protected_of_covered {H : SimpleGraph V} {w : Sym2 V → ℝ} {s f : ℕ}
    {e : Sym2 V} (h : Covered H w s f e) : Protected H w s f e := by
  classical
  intro F hF he a b hab Z hZ _ _
  have hzero : Z = ∅ := card_eq_zero.mp (by omega)
  let T := F.filter (fun d => d ∈ H.edgeSet)
  have pick : ∀ d : T, ∃ x, x ∈ d.val ∧ x ∉ e := by
    intro d
    obtain ⟨hd,hd'⟩ := mem_filter.mp d.property
    exact outside e d.val (by rintro rfl; contradiction) (H.not_isDiag_of_mem_edgeSet hd')
  choose g hg using pick
  let X := univ.image g
  have hX : X.card ≤ f := by
    apply card_image_le.trans
    rw [card_univ, Fintype.card_coe]
    exact (card_filter_le _ _).trans hF
  have hx : ∀ x ∈ X, x ∉ e := by
    intro x hx
    obtain ⟨d,_,rfl⟩ := mem_image.mp hx
    exact (hg d).2
  obtain ⟨p,hp,hc⟩ := h a b hab X hX (fun ha => hx a ha (by simp [← hab]))
    (fun hb => hx b hb (by simp [← hab]))
  have ok : ∀ d ∈ p.edges, d ∈ (H.deleteEdges F).edgeSet := by
    intro d hd
    have hd' := p.edges_subset_edgeSet hd
    rw [edgeSet_deleteEdges]
    refine ⟨hd',?_⟩
    intro hdf
    let i : T := ⟨d,mem_filter.mpr ⟨hdf,hd'⟩⟩
    exact hp (g i) (endpoint p hd _ (hg i).1) (mem_image_of_mem g (mem_univ i))
  exact ⟨p.transfer _ ok, by simp [Avoids,hzero],by simpa using hc⟩

omit [DecidableEq V] in
private theorem del_mono {H K : SimpleGraph V} (h : H ≤ K) (F : Finset (Sym2 V)) :
    H.deleteEdges F ≤ K.deleteEdges F := by
  apply edgeSet_subset_edgeSet.mp
  rw [edgeSet_deleteEdges,edgeSet_deleteEdges]
  exact Set.sdiff_subset_sdiff_left (edgeSet_mono h)

/-- Algorithm 1 for edge faults. As in the repository's vertex implementation
the recursion processes the tail first. -/
noncomputable def run (w : Sym2 V → ℝ) (k f : ℕ) :
    List (Sym2 V) → Finset (Sym2 V)
  | [] => ∅
  | e :: es => by
    classical
    exact let E := run w k f es
      if Protected (edgeGraph E) w k f e then E else insert e E

theorem run_subset (w : Sym2 V → ℝ) (k f : ℕ) (l : List (Sym2 V)) :
    run w k f l ⊆ l.toFinset := by
  classical
  induction l with
  | nil => simp [run]
  | cons e es ih =>
    simp only [run]
    split_ifs
    · exact ih.trans (by simp)
    · exact insert_subset (by simp) (ih.trans (by simp))

theorem run_covered (w : Sym2 V → ℝ) (k f : ℕ) (hk : 1 ≤ k)
    (hw : ∀ e, 0 ≤ w e) (l : List (Sym2 V)) (hl : ∀ e ∈ l, ¬ e.IsDiag) :
    ∀ e ∈ l, Protected (edgeGraph (run w k f l)) w k f e := by
  classical
  induction l with
  | nil => simp
  | cons e es ih =>
    have hi := ih (fun d hd => hl d (by simp [hd]))
    intro d hd
    simp only [run]
    split_ifs with hc
    · rcases List.mem_cons.mp hd with rfl | hd
      · exact hc
      · exact hi d hd
    · rcases List.mem_cons.mp hd with rfl | hd
      · apply protected_of_covered
        exact covered_of_mem hk hw ((mem_edgeGraph _ _).mpr ⟨mem_insert_self _ _, hl d (by simp)⟩)
      · intro F hF he
        exact covered_mono (del_mono (edgeGraph_mono (subset_insert _ _)) F) (hi d hd F hF he)

/-- Blocking for the actual recursive greedy algorithm and any tie ordering. -/
theorem run_blocking (w : Sym2 V → ℝ) (k f : ℕ)
    (hw : ∀ e, 0 ≤ w e) (l : List (Sym2 V))
    (hnd : l.Nodup) (hs : l.Pairwise (fun e d => w d ≤ w e))
    (hl : ∀ e ∈ l, ¬ e.IsDiag) :
    ∃ B : Finset (V × Sym2 V),
      IsBlockingSet (edgeGraph (run w k f l)) (k+1) (B : Set (V × Sym2 V)) ∧
      B.card ≤ f*(run w k f l).card := by
  classical
  induction l with
  | nil =>
    refine ⟨∅,⟨by simp,?_⟩,by simp [run]⟩
    intro a p hp
    cases p with
    | nil => exact (hp.ne_nil rfl).elim
    | cons h p => simp [run,edgeGraph] at h
  | cons e es ih =>
    obtain ⟨hne,hnd⟩ := List.nodup_cons.mp hnd
    obtain ⟨hmax,hs⟩ := List.pairwise_cons.mp hs
    obtain ⟨B,hB,hcard⟩ := ih hnd hs (fun d hd => hl d (by simp [hd]))
    simp only [run]
    split_ifs with hc
    · exact ⟨B,hB,hcard⟩
    · apply extend_blocking _ B w k f e (hl e (by simp)) _ (hw e) _ hB hcard (mt protected_of_covered hc)
      · exact fun he => hne (List.mem_toFinset.mp (run_subset w k f es he))
      · intro d hd
        exact hmax d (List.mem_toFinset.mp (run_subset w k f es hd))

variable [Fintype V]

/-- The weighted EFT greedy output graph. -/
noncomputable def output (G : SimpleGraph V) (w : Sym2 V → ℝ) (k f : ℕ) :
    SimpleGraph V := edgeGraph (run w k f (greedyInput G w))

theorem output_subgraph (G : SimpleGraph V) (w : Sym2 V → ℝ) (k f : ℕ) :
    output G w k f ≤ G := by
  apply edgeSet_subset_edgeSet.mp
  intro e he
  have h := run_subset w k f (greedyInput G w) ((mem_edgeGraph _ _).mp he).1
  exact mem_edgeFinset.mp ((mem_greedyInput G w e).mp (List.mem_toFinset.mp h))

theorem output_edgeFinset (G : SimpleGraph V) (w : Sym2 V → ℝ) (k f : ℕ) :
    (output G w k f).edgeFinset = run w k f (greedyInput G w) := by
  ext e
  constructor
  · intro he
    exact ((mem_edgeGraph _ _).mp (SimpleGraph.mem_edgeFinset.mp he)).1
  intro he
  apply SimpleGraph.mem_edgeFinset.mpr
  apply (mem_edgeGraph _ _).mpr
  refine ⟨he,?_⟩
  have h := run_subset w k f (greedyInput G w) he
  exact G.not_isDiag_of_mem_edgeFinset ((mem_greedyInput G w e).mp (List.mem_toFinset.mp h))

/-- Blocking specialized to the sorted algorithm on an arbitrary input graph. -/
theorem output_blocking (G : SimpleGraph V) (w : Sym2 V → ℝ) (k f : ℕ)
    (hw : ∀ e, 0 ≤ w e) :
    ∃ B : Finset (V × Sym2 V),
      IsBlockingSet (output G w k f) (k+1) (B : Set (V × Sym2 V)) ∧
      B.card ≤ f*(output G w k f).edgeFinset.card := by
  rw [output_edgeFinset]
  exact run_blocking w k f hw (greedyInput G w)
    ((greedyInput_perm G w).nodup_iff.mpr G.edgeFinset.nodup_toList)
    (greedyInput_sorted G w)
    (fun e he => G.not_isDiag_of_mem_edgeFinset ((mem_greedyInput G w e).mp he))

def EFT (G H : SimpleGraph V) (w : Sym2 V → ℝ) (k f : ℕ) : Prop :=
  H ≤ G ∧ ∀ F : Finset (Sym2 V), F.card ≤ f → ∀ u v,
    faultDistance (H.deleteEdges F) w ∅ u v ≤
      (k : ℝ≥0∞)*faultDistance (G.deleteEdges F) w ∅ u v

def VFT (G H : SimpleGraph V) (w : Sym2 V → ℝ) (k f : ℕ) : Prop :=
  H ≤ G ∧ ∀ F : Finset V, F.card ≤ f → ∀ u v,
    faultDistance H w F u v ≤ (k : ℝ≥0∞)*faultDistance G w F u v

theorem theorem6 (G : SimpleGraph V) (w : Sym2 V → ℝ) (k f : ℕ)
    (hk : 1 ≤ k) (hw : ∀ e, 0 ≤ w e) :
    VFT G (greedyOutput G w k f) w k f ∧ EFT G (output G w k f) w k f := by
  have hv := greedy_isVFTSpanner G w k f hk hw
  have he := output_subgraph G w k f
  refine ⟨⟨hv.1,hv.distance_le hk⟩,he,?_⟩
  intro F hF
  have ha : IsVFTSpanner (G.deleteEdges F) ((output G w k f).deleteEdges F) w k 0 := by
    apply covered_edges_spanner (del_mono he F)
    intro e hed
    rw [edgeSet_deleteEdges] at hed
    apply run_covered w k f hk hw (greedyInput G w) _ e _ F hF hed.2
    · intro d hd
      exact G.not_isDiag_of_mem_edgeFinset ((mem_greedyInput G w d).mp hd)
    · exact (mem_greedyInput G w e).mpr (mem_edgeFinset.mpr hed.1)
  exact ha.distance_le hk ∅ (by simp)

theorem blocking_size (H : SimpleGraph V) (k f : ℕ)
    (hk : 1 ≤ k) (hf : 1 ≤ f) (B : Finset (V × Sym2 V))
    (hB : IsBlockingSet H (2*k-1+1) (B : Set (V × Sym2 V)))
    (hc : B.card ≤ f*H.edgeFinset.card) :
    H.edgeFinset.card^k ≤ 72^k*(Fintype.card V)^(k+1)*f^(k-1) := by
  by_cases hn : 2*f ≤ Fintype.card V
  · rw [show 2*k-1+1 = 2*k by omega] at hB
    exact moore_substitution _ _ _ _ _ hf hk hn (mooreBound_two k hk)
      (blocking_extremal_bound_paper H B (2*k) f hf hB hc)
  · apply dense_fault_power_bound _ _ _ _ 2 hk (by omega) (by omega)
    have he := H.card_edgeFinset_le_card_choose_two
    rw [Nat.choose_two_right] at he
    have hd := Nat.div_le_self (Fintype.card V * (Fintype.card V - 1)) 2
    have hp := Nat.mul_le_mul_left (Fintype.card V) (Nat.sub_le (Fintype.card V) 1)
    nlinarith

theorem theorem1 (G : SimpleGraph V) (w : Sym2 V → ℝ) (k f : ℕ)
    (hk : 1 ≤ k) (hf : 1 ≤ f) (hw : ∀ e, 0 ≤ w e) :
    let A := greedyOutput G w (2*k-1) f
    let B := output G w (2*k-1) f
    let M := 72^k*(Fintype.card V)^(k+1)*f^(k-1)
    VFT G A w (2*k-1) f ∧ A.edgeFinset.card^k ≤ M ∧
    EFT G B w (2*k-1) f ∧ B.edgeFinset.card^k ≤ M := by
  obtain ⟨hv,he⟩ := theorem6 G w (2*k-1) f (by omega) hw
  obtain ⟨B,hB,hc⟩ := output_blocking G w (2*k-1) f hw
  exact ⟨hv,corollary_two_size G w k f hk hf hw,he,blocking_size _ k f hk hf B hB hc⟩

end FixedStretch
