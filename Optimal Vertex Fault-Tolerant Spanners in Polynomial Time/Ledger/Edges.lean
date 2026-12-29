import PolynomialVFT.Fast
import VFTSpanners.ShortestPaths

noncomputable section
namespace PolynomialVFT.Ledger
open SimpleGraph Finset VFTSpanners
open scoped ENNReal
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V] {G H : SimpleGraph V} {w : Sym2 V → ℝ} {t f : ℕ}

/-- Choose at most one vertex per failed edge, avoiding both ends of the
surviving edge under test. The chosen vertex set is local to that test. -/
theorem block (D : Labels V) (u v : V) (hd : s(u,v) ∉ D) :
    ∃ F : Finset V, F.card ≤ D.card ∧ u ∉ F ∧ v ∉ F ∧
      ∀ e ∈ D, ¬e.IsDiag → ∃ z ∈ e, z ∈ F := by
  induction D using Finset.induction_on with
  | empty => exact ⟨∅,by simp⟩
  | @insert e D he ih =>
    obtain ⟨F,hF,hu,hv,h⟩ := ih (fun hm => hd (mem_insert_of_mem hm))
    rw [card_insert_of_notMem he]
    by_cases hdg : e.IsDiag
    · refine ⟨F,by omega,hu,hv,fun a ha hnd => ?_⟩
      exact h a ((mem_insert.mp ha).resolve_left (fun heq => hnd (heq ▸ hdg))) hnd
    have hz : ∃ z ∈ e, z ≠ u ∧ z ≠ v := by
      induction e using Sym2.ind with
      | _ x y =>
        have hne : x ≠ y := by simpa using hdg
        have hn : s(u,v) ≠ s(x,y) := fun heq => hd (mem_insert.mpr (Or.inl heq))
        rw [ne_eq,Sym2.eq_iff] at hn
        by_cases hx : x = u ∨ x = v
        · exact ⟨y,Sym2.mem_mk_right _ _,by grind⟩
        · exact ⟨x,Sym2.mem_mk_left _ _,by grind⟩
    obtain ⟨z,hz,hzu,hzv⟩ := hz
    refine ⟨insert z F,(card_insert_le _ _).trans (by omega),by simp [hu,hzu.symm],
      by simp [hv,hzv.symm],fun a ha hnd => ?_⟩
    rcases mem_insert.mp ha with rfl|hm
    · exact ⟨z,hz,mem_insert_self _ _⟩
    obtain ⟨b,hb,hb'⟩ := h a hm hnd
    exact ⟨b,hb,mem_insert_of_mem hb'⟩

variable [Fintype V]

theorem cover (hs : Stretch G H w t f) (hw : ∀ e, 0 ≤ w e) {u v : V} (ha : G.Adj u v) :
    Covered H w t f s(u,v) := by
  apply (covered_iff_distance H w hw t f _).mpr
  intro x y he F hF hx hy
  have hxy : G.Adj x y := (mem_edgeSet G).mp (he.symm ▸ (mem_edgeSet G).mpr ha)
  have hh := (distance_le_iff_exists_walk G w hw F x y (w s(u,v)) (hw _)).mpr
    ⟨hxy.toWalk,by simpa [Avoids] using And.intro hx hy,by simp [Adj.toWalk,he]⟩
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]
  exact (hs.2 F hF x y).trans (mul_le_mul_of_nonneg_left hh bot_le)

def intact (D : Labels V) {u v : V} (p : G.Walk u v) := ∀ e ∈ p.edges, e ∉ D

def edgeDistance (G : SimpleGraph V) (w : Sym2 V → ℝ) (D : Labels V) (u v : V) : ℝ≥0∞ :=
  ⨅ p : {p : G.Walk u v // intact D p}, ENNReal.ofReal (walkWeight w p.val)

theorem replaceWalk (hs : Stretch G H w t f) (hw : ∀ e, 0 ≤ w e)
    (D : Labels V) (hD : D.card ≤ f) {u v : V} (p : G.Walk u v) (hp : intact D p) :
    ∃ q : H.Walk u v, intact D q ∧ walkWeight w q ≤ (t:ℝ)*walkWeight w p := by
  induction p with
  | nil => exact ⟨.nil,by simp [intact]⟩
  | @cons u v z h p ih =>
    obtain ⟨F,hF,hu,hv,hb⟩ := block D u v (hp _ (by simp))
    obtain ⟨q,hq,hc⟩ := cover hs hw h u v rfl F (hF.trans hD) hu hv
    obtain ⟨r,hr,hrc⟩ := ih (fun e he => hp e (by simp [he]))
    refine ⟨q.append r,?_,by rw [walkWeight_append,walkWeight_cons,mul_add];exact add_le_add hc hrc⟩
    intro e he heD
    rw [Walk.edges_append,List.mem_append] at he
    rcases he with he|he
    · obtain ⟨x,hx,hxF⟩ := hb e heD (H.not_isDiag_of_mem_edgeSet (q.edges_subset_edgeSet he))
      exact hq x (Walk.mem_support_of_mem_edges he hx) hxF
    exact hr e he heD

/-- Additional properties, pages 4–5 and 20. Every successful VFT output
already tolerates the same number of edge failures at the same stretch. -/
theorem edgeFaults (hs : Stretch G H w t f) (hw : ∀ e, 0 ≤ w e) (ht : 1 ≤ t) :
    H ≤ G ∧ ∀ D : Labels V, D.card ≤ f → ∀ u v,
      edgeDistance H w D u v ≤ (t:ℝ≥0∞)*edgeDistance G w D u v := by
  refine ⟨hs.1,fun D hD u v => ?_⟩
  unfold edgeDistance
  rw [ENNReal.mul_iInf_of_ne (by exact_mod_cast (by omega : t ≠ 0)) (by simp)]
  apply le_iInf
  intro p
  obtain ⟨q,hq,hc⟩ := replaceWalk hs hw D hD p.val p.property
  refine (iInf_le (fun q : {q : H.Walk u v // intact D q} =>
    ENNReal.ofReal (walkWeight w q.val)) ⟨q,hq⟩).trans ?_
  simpa [ENNReal.ofReal_mul (Nat.cast_nonneg (α:=ℝ) t)] using ENNReal.ofReal_le_ofReal hc

end PolynomialVFT.Ledger
