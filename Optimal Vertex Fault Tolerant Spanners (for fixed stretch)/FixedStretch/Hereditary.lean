import FixedStretch.Regularize

namespace FixedStretch
open SimpleGraph VFTSpanners Finset
attribute [local instance] Classical.propDecidable

variable {V : Type} [DecidableEq V]

/-- Monotonicity of failure passes to any subsequence of selected edges.
This avoids depending on a second run's order for equal weights. -/
theorem subset_blocking (w : Sym2 V → ℝ) (s f : ℕ)
    (hw : ∀ e, 0 ≤ w e) (l : List (Sym2 V))
    (hs : l.Pairwise (fun e d => w d ≤ w e)) (hl : ∀ e ∈ l, ¬ e.IsDiag)
    (U : Finset (Sym2 V)) (hu : U ⊆ greedyEdges w s f l ∨ U ⊆ run w s f l) :
    ∃ B : Finset (V × Sym2 V), IsBlockingSet (edgeGraph U) (s+1) (B : Set (V × Sym2 V)) ∧
      B.card ≤ f*U.card := by
  induction l generalizing U with
  | nil =>
    have he : U = ∅ := by simpa [greedyEdges,run] using hu
    subst U
    exact greedy_blocking w s f hw [] (by simp) (by simp) (by simp)
  | cons e l ih =>
    obtain ⟨hm,ht⟩ := List.pairwise_cons.mp hs
    have next := ih ht (fun d hd => hl d (by simp [hd]))
    have hstep : ∀ E : Finset (Sym2 V), E ⊆ l.toFinset →
        (E = greedyEdges w s f l ∨ E = run w s f l) →
        (U ⊆ E ∨ (U ⊆ insert e E ∧ ¬ Covered (edgeGraph E) w s f e)) →
        ∃ B : Finset (V × Sym2 V), IsBlockingSet (edgeGraph U) (s+1) (B : Set (V × Sym2 V)) ∧
          B.card ≤ f*U.card := by
      intro E hE he h
      have rec' : ∀ T ⊆ E, ∃ B : Finset (V × Sym2 V),
          IsBlockingSet (edgeGraph T) (s+1) (B : Set (V × Sym2 V)) ∧ B.card ≤ f*T.card := by
        intro T hT
        apply next
        rcases he with rfl|rfl
        · exact Or.inl hT
        · exact Or.inr hT
      by_cases hsub : U ⊆ E
      · exact rec' U hsub
      obtain ⟨hi,hc⟩ := h.resolve_left hsub
      have heU : e ∈ U := by
        by_contra hn
        exact hsub fun x hx => (mem_insert.mp (hi hx)).resolve_left (fun he => hn (he ▸ hx))
      have hdel : U.erase e ⊆ E := fun x hx =>
        (mem_insert.mp (hi (mem_of_mem_erase hx))).resolve_left (mem_erase.mp hx).1
      obtain ⟨B,hB,hcard⟩ := rec' _ hdel
      have hnew := extend_blocking _ B w s f e (hl _ (by simp)) (notMem_erase _ _)
        (hw e) (fun d hd => hm d (List.mem_toFinset.mp (hE (hdel hd)))) hB hcard
        (mt (covered_mono (edgeGraph_mono hdel)) hc)
      rwa [insert_erase heU] at hnew
    rcases hu with h|h
    · apply hstep _ (greedyEdges_subset w s f l) (.inl rfl)
      simp only [greedyEdges] at h
      split_ifs at h with hc
      · exact Or.inl h
      · exact Or.inr ⟨h,hc⟩
    · apply hstep _ (run_subset w s f l) (.inr rfl)
      simp only [run] at h
      split_ifs at h with hc
      · exact Or.inl h
      · exact Or.inr ⟨h,mt protected_of_covered hc⟩

variable [Fintype V]

omit [Fintype V] in
theorem pullback {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (i : W ↪ V) (s f : ℕ)
    {B : Finset (V × Sym2 V)}
    (hB : IsBlockingSet (edgeGraph (H.edgeFinset.map i.sym2Map)) s (B : Set (V × Sym2 V)))
    (hc : B.card ≤ f*(H.edgeFinset.map i.sym2Map).card) :
    ∃ C : Finset (W × Sym2 W), IsBlockingSet H s (C : Set (W × Sym2 W)) ∧
      C.card ≤ f*H.edgeFinset.card := by
  let j := i.prodMap i.sym2Map
  let C := univ.filter fun z => j z ∈ B ∧ z.2 ∈ H.edgeSet
  have hi : ∀ ⦃z⦄, z ∈ C → j z ∈ B ∧ z.2 ∈ H.edgeSet :=
    fun _ hz => (mem_filter.mp hz).2
  let J := edgeGraph (H.edgeFinset.map i.sym2Map)
  let ι : H →g J := {
    toFun := i
    map_rel' := by
      intro a b hab
      apply (mem_edgeSet _).mp
      apply (mem_edgeGraph _ _).mpr
      exact ⟨mem_map.mpr ⟨s(a,b),mem_edgeFinset.mpr ((mem_edgeSet _).mpr hab),rfl⟩,
        i.injective.ne hab.ne⟩ }
  refine ⟨C,⟨?_,?_⟩,?_⟩
  · intro x e hz
    obtain ⟨hm,he⟩ := hi hz
    exact ⟨he,fun hx => (hB.1 (v := i x) (e := i.sym2Map e) hm).2
      (Sym2.mem_map.mpr ⟨x,hx,rfl⟩)⟩
  · intro a p hp hl
    obtain ⟨x,e,hxe,hx,he⟩ := hB.2 (p.map ι) (hp.map i.injective) (by simpa using hl)
    rw [Walk.support_map] at hx
    rw [Walk.edges_map] at he
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
    exact ⟨y,d,mem_filter.mpr ⟨mem_univ _,hxe,p.edges_subset_edgeSet hd⟩,hy,hd⟩
  · rw [card_map] at hc
    exact (card_le_card_of_injOn j (fun _ h => (hi h).1) j.injective.injOn).trans hc

theorem induced_blocking (G H : SimpleGraph V) (w : Sym2 V → ℝ) (k f : ℕ)
    (hk : 1 ≤ k) (hw : ∀ e, 0 ≤ w e)
    (h : H = greedyOutput G w (2*k-1) f ∨ H = output G w (2*k-1) f)
    (S : Finset V) :
    let J := H.induce (↑S : Set V)
    ∃ B : Finset ((↑S : Set V) × Sym2 (↑S : Set V)),
      IsBlockingSet J (2*k) (B : Set ((↑S : Set V) × Sym2 (↑S : Set V))) ∧
      B.card ≤ f*J.edgeFinset.card := by
  let i := Function.Embedding.subtype (fun x => x ∈ (↑S : Set V))
  let J := H.induce (↑S : Set V)
  have hs : J.edgeFinset.map i.sym2Map ⊆ H.edgeFinset := by
    intro d hd
    obtain ⟨e,he,rfl⟩ := mem_map.mp hd
    let j : J →g H := ⟨i,fun h => h⟩
    exact mem_edgeFinset.mpr (j.map_mem_edgeSet (mem_edgeFinset.mp he))
  obtain ⟨B,hB,hc⟩ := subset_blocking w (2*k-1) f hw (greedyInput G w)
    (greedyInput_sorted G w)
    (fun e he => G.not_isDiag_of_mem_edgeFinset ((mem_greedyInput G w e).mp he))
    (J.edgeFinset.map i.sym2Map) (by
      rcases h with rfl|rfl
      · left; rwa [greedyOutput_edgeFinset] at hs
      · right; rwa [output_edgeFinset] at hs)
  rw [show 2*k-1+1 = 2*k by omega] at hB
  exact pullback J i _ _ hB hc

def walkConstant (k : ℕ) :=
  let R := Reg.ratio (2*k)
  let Q := 4*(4*R)^k
  let C := factor (k-2) (mult R Q (k-2)) R
  R^(2*k)*2^2*C*2^(k-1)

/-- A second, walk-based end-to-end size proof for either output, without
using the sampling bound or the Moore result. Constants depend only on k. -/
theorem walk_upper (G H : SimpleGraph V) (w : Sym2 V → ℝ) (k f : ℕ)
    (hk : 2 ≤ k) (hf : 1 ≤ f) (hw : ∀ e, 0 ≤ w e)
    (h : H = greedyOutput G w (2*k-1) f ∨ H = output G w (2*k-1) f) :
    H.edgeFinset.card^k ≤ 4^k*(walkConstant k + 1)*(Fintype.card V)^(k+1)*f^(k-1) := by
  by_cases hn : 0 < Fintype.card V
  case neg =>
    have he := H.card_edgeFinset_le_card_choose_two
    rw [show Fintype.card V = 0 by omega,Nat.choose_two_right] at he
    simp [show H.edgeFinset.card = 0 by simpa using he,show k ≠ 0 by omega]
  by_cases hd : 4^k*(Fintype.card V)^(k+1) ≤ H.edgeFinset.card^k
  case neg =>
    apply (lt_of_not_ge hd).le.trans
    exact (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  obtain ⟨S,hs,⟨D,hD⟩,_,hm⟩ := Reg.lemma5 H k (by omega) hn hd
  obtain ⟨B,hB,hc⟩ := induced_blocking G H w k f (by omega) hw h S
  have hreg : Reg.edges H S ^ k ≤ walkConstant k * S.card^(k+1)*f^(k-1) := by
    have hx := regular_bound (H.induce (↑S : Set V)) k (Reg.ratio (2*k)) D f hk hf
      (show 0 < Reg.ratio (2*k) by unfold Reg.ratio; positivity) hB hc (fun x => (hD x).1) (fun x => (hD x).2)
    rw [show Fintype.card (↑S : Set V) = S.card by simp] at hx
    exact hx
  apply Nat.le_of_mul_le_mul_right _ (show 0 < S.card^(k+1) from pow_pos (card_pos.mpr hs) _)
  apply hm.trans
  rw [mul_pow]
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hreg)).trans
  exact (le_of_eq (by ring : 4^k*(walkConstant k * S.card^(k+1)*f^(k-1))*
    (Fintype.card V)^(k+1) = 4^k*walkConstant k*(Fintype.card V)^(k+1)*f^(k-1)*S.card^(k+1))).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.le_succ _)))))

end FixedStretch
