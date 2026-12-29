import BodwinFlics.Circuit

/-! §2.3. Actual low-weight cycles, represented by their unique traversal
starting with the specified chord in the specified direction. -/
namespace BodwinFlics
open SimpleGraph LightSpanners VFTSpanners Finset
attribute [local instance] Classical.propDecidable
variable {n N k s c : ℕ} {F : SimpleGraph (Fin n)} {u v : Fin n}
  (h : 4*(k*s)*n ≤ N) (ω : Experiment n k s)

theorem liftAdj (e : F.Adj u v) :
    (assembly (chordsOf h ω F)).Adj (port h ω u v) (port h ω v u) :=
  (expanded_adjacency h ω F).mpr (.inr ⟨u,v,e,rfl,rfl⟩)

abbrev ComplementPath (_e : F.Adj u v) :=
  (assembly (chordsOf h ω F)).Walk (port h ω v u) (port h ω u v)

theorem chord_weight_test (hs : 3 ≤ s) (e : F.Adj u v) (p : ComplementPath h ω e)
    (hp : (Walk.cons (liftAdj h ω e) p).IsCycle) :
    normalizedCycleWeight (weights (chordsOf h ω F) s) _ hp ≤ threshold k s ↔
      (s:ℝ) + walkWeight (weights (chordsOf h ω F) s) p ≤ threshold k s*s := by
  let w := weights (chordsOf h ω F) (s:ℝ)
  let q := Walk.cons (liftAdj h ω e) p
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
  have he : s(port h ω u v,port h ω v u) ∈ chordsOf h ω F :=
    (chord_iff h ω F).mpr ⟨u,v,e,rfl,rfl⟩
  have hw : w s(port h ω u v,port h ω v u) = s := by simp [w,weights,he]
  have hmax : cycleMaxWeight w q hp = s := by
    obtain ⟨⟨d,_,hd⟩,hhi⟩ := cycleMaxWeight_spec w q hp
    apply le_antisymm
    · rw [hd]
      unfold w weights
      split <;> first | exact le_rfl | exact hs'
    · exact hw.ge.trans (hhi _ (by simp [q]))
  change walkWeight w q / cycleMaxWeight w q hp ≤ _ ↔ _
  rw [hmax, div_le_iff₀ (show 0 < (s:ℝ) from zero_lt_one.trans_le hs')]
  unfold q
  rw [walkWeight_cons,hw]

theorem short_length {a b : Fin N} (hs : 3 ≤ s)
    (p : (assembly (chordsOf h ω F)).Walk a b)
    (hw : (s:ℝ) + walkWeight (weights (chordsOf h ω F) s) p ≤ threshold k s*s) :
    p.length ≤ 3*(k*s) := by
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
  have hl : (p.length:ℝ) ≤ walkWeight (weights (chordsOf h ω F) s) p := by
    rw [← walkWeight_eq_length_of_unit (fun _ => 1) p (fun _ _ => rfl)]
    exact walkWeight_mono p (fun e _ => weights_ge hs' e)
  have hb := hw.trans (threshold_cap hs k)
  have hh : (p.length:ℝ) ≤ 3*↑(k*s) := by linarith
  exact_mod_cast hh

noncomputable def liftedCycles (e : F.Adj u v) (c : ℕ) :
    Finset (ComplementPath h ω e) :=
  ((range (3*(k*s)+1)).biUnion (fun j =>
    (assembly (chordsOf h ω F)).finsetWalkLength j (port h ω v u) (port h ω u v))).filter
      (fun p => (Walk.cons (liftAdj h ω e) p).IsCycle ∧
        (p.edges.filter (· ∈ chordsOf h ω F)).length + 1 = 2*k+2*c ∧
        (s:ℝ) + walkWeight (weights (chordsOf h ω F) s) p ≤ threshold k s*s)

theorem mem_lifted (hs : 3 ≤ s) (e : F.Adj u v) (p : ComplementPath h ω e) :
    p ∈ liftedCycles h ω e c ↔
      ∃ hp : (Walk.cons (liftAdj h ω e) p).IsCycle,
        (((Walk.cons (liftAdj h ω e) p).edges).filter (· ∈ chordsOf h ω F)).length = 2*k+2*c ∧
        normalizedCycleWeight (weights (chordsOf h ω F) s) _ hp ≤ threshold k s := by
  have he : s(port h ω u v,port h ω v u) ∈ chordsOf h ω F :=
    (chord_iff h ω F).mpr ⟨u,v,e,rfl,rfl⟩
  simp only [liftedCycles,mem_filter,Walk.edges_cons,List.filter_cons,he,decide_true,
    ite_true,List.length_cons,chord_weight_test h ω hs e p]
  constructor
  · exact fun hh => ⟨hh.2.1,hh.2.2⟩
  · rintro ⟨hp,hlen,hw⟩
    refine ⟨mem_biUnion.mpr ⟨p.length,mem_range.mpr ?_,mem_finsetWalkLength_iff.mpr rfl⟩,
      hp,hlen,hw⟩
    exact Nat.lt_succ_of_le (short_length h ω hs p hw)

end BodwinFlics
