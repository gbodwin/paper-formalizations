import BodwinFlics.Projection
import BodwinFlics.Complement
/-! §2.3. A short lifted cycle containing a specified heavy chord
projects to a nonempty trail, with a bound on all connector gaps. -/
namespace BodwinFlics
open SimpleGraph LightSpanners VFTSpanners
attribute [local instance] Classical.propDecidable
variable {n N B : ℕ} (h : 4*B*n ≤ N) (ω : Fin n × Fin n → Fin B)
  {F : SimpleGraph (Fin n)} {u v : Fin n} {s : ℝ}

set_option maxHeartbeats 400000 in
theorem project_cycle (hs : 1 ≤ s) (e : F.Adj u v) {a : Fin N}
    (p : (assembly (chordsOf h ω F)).Walk a a) (hp : p.IsCycle)
    (he : liftEdge h ω s(u,v) ∈ p.edges)
    (hl : walkWeight (weights (chordsOf h ω F) s) p ≤ 3*B) :
    ∃ q : F.Walk v u, (Walk.cons e q).IsCircuit ∧
      (Walk.cons e q).length = (p.edges.filter (· ∈ chordsOf h ω F)).length ∧
      (steps ω q u v : ℝ) + (Walk.cons e q).length*s ≤
        walkWeight (weights (chordsOf h ω F) s) p := by
  have hmem : s(port h ω u v,port h ω v u) ∈ chordsOf h ω F :=
    (chord_iff h ω F).mpr ⟨u,v,e,rfl,rfl⟩
  rw [liftEdge_pair] at he
  obtain ⟨r,hr⟩ := directed_complement p he
  have hw := weight_complement p r hr (weights (chordsOf h ω F) s)
  rw [show weights (chordsOf h ω F) s s(port h ω u v, port h ω v u) = s by
    simp [weights,hmem]] at hw
  obtain ⟨q,hq,hstep⟩ := project_walk h ω F hs r rfl (u := v) (a := u) .nil (by
    rw [Walk.length_nil, Nat.cast_zero]
    linarith)
  have hperm : ((Walk.cons e q).edges.map (liftEdge h ω)).Perm
      (p.edges.filter (· ∈ chordsOf h ω F)) := by
    have hf := hr.filter (fun z => decide (z ∈ chordsOf h ω F))
    simpa only [Walk.edges_cons,List.map_cons,liftEdge_pair,hq,
      List.filter_cons, hmem,decide_true,ite_true] using hf
  have hnd := hperm.nodup_iff.mpr (hp.isTrail.edges_nodup.filter _)
  refine ⟨q,⟨⟨List.Nodup.of_map _ hnd⟩,by simp⟩,?_,?_⟩
  · simpa only [List.length_map,Walk.length_edges] using hperm.length_eq
  · rw [Walk.length_cons,Nat.cast_add,Nat.cast_one]
    simp only [Walk.length_nil,Nat.cast_zero] at hstep
    linarith

theorem circuit_lower {m : ℕ} (hg : HighGirth F m) {p : F.Walk u u} (hp : p.IsCircuit) :
    m < p.length :=
  (hg _ _ hp.isCycle_cycleBypass).trans_le p.length_cycleBypass_le_length

theorem circuit_minimal {m : ℕ} (hg : HighGirth F m) {p : F.Walk u u}
    (hp : p.IsCircuit) (hl : p.length ≤ m+1) : p.IsCycle := by
  by_contra hn
  have := hp.length_cycleBypass_lt_iff_not_isCycle.mpr hn
  have := hg _ _ hp.isCycle_cycleBypass
  omega

/-- Lemma 12 in finite form, allowing any threshold g satisfying the
spacer constraint. The intended values are B = ks and g = 2k(1+1/s). -/
theorem lemma12 {k : ℕ} {g : ℝ} (hN : 3 ≤ N) (hs : 1 ≤ s)
    (hg : 0 ≤ g) (hgN : g < N) (hb : g*s ≤ 3*B)
    (hF : HighGirth F (2*k-1)) {a : Fin N}
    (p : (assembly (chordsOf h ω F)).Walk a a) (hp : p.IsCycle)
    (hl : normalizedCycleWeight (weights (chordsOf h ω F) s) p hp ≤ g) :
    let L := (p.edges.filter (· ∈ chordsOf h ω F)).length
    2*k ≤ L ∧ (L:ℝ) ≤ g := by
  have hs' : 0 < s := zero_lt_one.trans_le hs
  have hpos : ∀ e ∈ (assembly (chordsOf h ω F)).edgeSet, 0 < weights (chordsOf h ω F) s e :=
    fun e _ => zero_lt_one.trans_le (weights_ge hs _)
  have hw := (div_le_iff₀ (cycleMaxWeight_pos hpos p hp)).mp hl
  obtain ⟨d,hd,hmax⟩ := (cycleMaxWeight_spec (weights (chordsOf h ω F) s) p hp).1
  rw [hmax] at hw
  have he : ∃ e ∈ p.edges, e ∈ chordsOf h ω F := by
    by_contra! hn
    rw [show weights (chordsOf h ω F) s d = 1 by simp [weights,hn d hd],mul_one] at hw
    exact hgN.not_ge ((no_chord_long hN (valid_chords h ω F) p hp hn s).trans hw)
  have hws : walkWeight (weights (chordsOf h ω F) s) p ≤ g*s := by
    refine hw.trans (mul_le_mul_of_nonneg_left ?_ hg)
    unfold weights
    split <;> first | exact le_rfl | exact hs
  obtain ⟨e,he,hm⟩ := he
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hm
  revert he hz
  refine Sym2.inductionOn z ?_
  intro i j hj hij
  have e : F.Adj i j := (mem_edgeSet F).mp (mem_edgeFinset.mp hj)
  obtain ⟨q,hq,hL,hgap⟩ := project_cycle h ω hs e p hp hij (hws.trans hb)
  dsimp only
  rw [← hL]
  have hh := circuit_lower hF hq
  refine ⟨by omega, (mul_le_mul_iff_left₀ hs').mp ?_⟩
  exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (hgap.trans hws)

end BodwinFlics
