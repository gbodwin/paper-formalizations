import UniqueShortestPaths.Replacement
import UniqueShortestPaths.Preprocess
import UniqueShortestPaths.Shadow
import UniqueShortestPaths.Example
import UniqueShortestPaths.Scope
import Mathlib.Data.List.Infix

/-! Supplementary finite claims from §§1–4. -/
noncomputable section
namespace UniqueShortestPaths.FiniteSteps
open List
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
variable {I V : Type*}

def pieces (l : List V) := l.tails.flatMap List.inits

theorem member {p q : Path V} (h : p.nodes <:+: q.nodes) :
    p.nodes ∈ pieces q.nodes := by
  obtain ⟨t,hp,hq⟩ := infix_iff_prefix_suffix.mp h
  exact List.mem_flatMap.mpr ⟨t,(mem_tails _ _).mpr hq,(mem_inits _ _).mpr hp⟩

theorem certify (P : I → Path V) (h : ∀ i j, ∀ p ∈ pieces (P i).nodes,
    ∀ q ∈ pieces (P j).nodes, p.head? = q.head? → p.getLast? = q.getLast? →
      p.head? ≠ p.getLast? → p = q) : Consistent P := by
  intro i j p q hp hq hs ht hn
  apply Path.nodes_inj
  exact h i j _ (member hp) _ (member hq)
    (by rw [(Shadow.ends p).1,(Shadow.ends q).1,hs])
    (by rw [(Shadow.ends p).2,(Shadow.ends q).2,ht])
    (by rw [(Shadow.ends p).1,(Shadow.ends p).2]; simpa using hn)

theorem figure_two_regular : (∀ i, (figure false i).Simple) ∧ Consistent (figure false) := by
  constructor
  · unfold Path.Simple; decide +kernel
  apply certify
  decide +kernel

abbrev F := Fin 3
def arc (a b : F) : Path F := .step a (.last b)
def route : Path F := .step 0 (arc 1 2)
def conflict (i : Bool) := if i then route else arc 0 2

theorem figure_one : (¬ Strong (fun _ : Unit => arc 0 0)) ∧
    (∀ i, (conflict i).Simple) ∧ ¬ Consistent conflict ∧ ¬ Strong conflict := by
  have bad : ¬ Consistent conflict := by
    intro h
    have he := h false true (arc 0 2) route (infix_refl _) (infix_refl _) rfl rfl (by decide)
    exact (by decide : arc 0 2 ≠ route) he
  refine ⟨fun h => ?_,?_,bad,fun h => bad (strong_regular h).2⟩
  · exact (by decide : ¬ (arc 0 0).nodes.Nodup) ((strong_regular h).1 ())
  · unfold Path.Simple; decide +kernel

/-- In particular every family left by a split or vertex deletion in
the second panel, after discarding trivial repetitions of the same word. -/
theorem all_short [Fintype I] [Fintype V] (P : I → Path V)
    (hs : ∀ i, (P i).Simple) (hl : ∀ i, (P i).nodes.length ≤ 2) : Strong P := by
  have hc : Consistent P := by
    intro i j p q hp hq he ht hn
    have aux (r : Path V) (h : r.nodes.length ≤ 2) (ne : r.source ≠ r.target) :
        r = .step r.source (.last r.target) := by
      cases r with
      | last => exact (ne rfl).elim
      | step a s =>
        cases s with
        | last => rfl
        | step b t => have := List.length_pos_iff.mpr t.nodes_ne_nil; simp only [Path.nodes,List.length_cons] at h; omega
    exact (aux p (hp.length_le.trans (hl i)) hn).trans
      ((by rw [he,ht] : Path.step p.source (.last p.target) = Path.step q.source (.last q.target)).trans
        (aux q (hq.length_le.trans (hl j)) (by rwa [← he,← ht])).symm)
  apply (Reduction.discard_short hs hc).mpr
  refine ⟨∅,0,?_⟩
  rintro _ ⟨⟨i,rfl⟩,h⟩
  exact (not_le.mpr (show (P i).nodes.length < 3 from Nat.lt_succ_of_le (hl i)) h).elim

def example6 := Reduction.extend (arc 0 2) (fun _ : Unit => Path.step 2 (arc 1 0))

theorem reversal_example : Strong example6 ∧ ¬ UndirectedStrong example6 := by
  constructor
  · apply Reduction.restore
    · unfold Path.Simple; decide +kernel
    · decide +kernel
    · unfold Path.Simple; decide +kernel
    · apply certify; decide +kernel
    · apply LP.small
      · unfold Path.Simple; decide +kernel
      · decide +kernel
  intro h
  have hc := (strong_regular ((corollary_1_15 _).mp h)).2
  have he := hc (false,none) (true,some ()) (arc 0 2) route (infix_refl _) (infix_refl _)
    rfl rfl (by decide)
  exact (by decide : arc 0 2 ≠ route) he

/-- Isolating any absent vertices preserves an exact realizing graph. -/
theorem isolate [Fintype V] (P : I → Path V) (A : Set V)
    (h : ∀ i, ∀ v ∈ (P i).nodes, v ∈ A) :
    Strong P ↔ ∃ E w, Realizes P E w ∧ ∀ e ∈ E, e.val.1 ∈ A ∧ e.val.2 ∈ A := by
  constructor
  · rintro ⟨E,w,hw⟩
    refine ⟨used P,w,fun i => ⟨⟨(hw i).1.1,fun _ he => ⟨i,he⟩⟩,
      fun q hq => (hw i).2 q ⟨hq.1,fun e he => hw.subset (hq.2 e he)⟩⟩,?_⟩
    rintro e ⟨i,hi⟩
    exact ⟨h i _ (Path.source_of_flow hi),h i _ (Path.flow_in hi)⟩
  · rintro ⟨E,w,hw,_⟩
    exact ⟨E,w,hw⟩

/-- Separating simple alternatives by omitting a prescribed arc. -/
theorem omitted {p q : Path V} (hp : p.Simple) (h : Competes p q) :
    ∃ e, 0 < p.flow e ∧ q.flow e = 0 := by
  by_contra! hn
  apply h.2.2.2
  exact (Path.eq_of_uses h.2.2.1 (Path.simple_proper hp) h.1.symm h.2.1.symm
    fun e he => (q.nonneg e).lt_of_ne (Ne.symm (hn e he))).symm

theorem separation [Fintype V] [Fintype I] (P : I → Path V) (hp : ∀ i, (P i).Simple) :
    Strong P ↔ ∃ w : Vector V,
      (∀ c : Path V, c.Circuit → 0 < c.cost w) ∧
      ∀ i e, 0 < (P i).flow e → ∀ q : Path V, q.Simple →
        q.source = (P i).source → q.target = (P i).target → q.flow e = 0 →
          (P i).cost w < q.cost w := by
  rw [lemma_3_7]
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨w,fun c hc => ?_,fun i e he q hq hs ht hz => ?_⟩
    · simpa [matrix,Path.cost_flow] using hw (.inr ⟨c,hc⟩)
    have hne : q ≠ P i := fun h => (ne_of_gt he) (h ▸ hz)
    simpa [matrix,sub_dotProduct,Path.cost_flow] using
      hw (.inl ⟨(i,q),hs,ht,hq,hne⟩)
  rintro ⟨w,hc,hw⟩
  refine ⟨w,?_⟩
  rintro (⟨⟨i,q⟩,h⟩|⟨c,h⟩)
  · obtain ⟨e,he,hz⟩ := omitted (hp i) h
    simpa [matrix,sub_dotProduct,Path.cost_flow] using hw i e he q h.2.2.1 h.1 h.2.1 hz
  simpa [matrix,Path.cost_flow] using hc c h

/-- Fact 3.8. Two different pairings of branches, with fixed source,
sink, junction and demand, and without repeated vertices. -/
def branch (x y : Fin 7) : Path (Fin 7) := .step 0 (.step x (.step 3 (.step y (.last 6))))

theorem distinct_decompositions :
    let a := branch 1 4
    let b := branch 2 5
    let c := branch 1 5
    let d := branch 2 4
    a.Simple ∧ b.Simple ∧ c.Simple ∧ d.Simple ∧ a ≠ c ∧ a ≠ d ∧
    a.flow + b.flow = c.flow + d.flow ∧ IsFlow 0 6 2 (a.flow + b.flow) := by
  dsimp only
  refine ⟨?_,?_,?_,?_,by decide,by decide,?_,?_,?_,?_⟩
  · unfold Path.Simple; decide
  · unfold Path.Simple; decide
  · unfold Path.Simple; decide
  · unfold Path.Simple; decide
  · simp [branch,Path.flow,Path.source]; abel
  · norm_num
  · exact add_nonneg (Path.nonneg _) (Path.nonneg _)
  · simp [branch,Path.source,Path.target,two_smul]

/-- Page 29. The identity is shadow-safe before deleting vertex 4.
After deletion a new competitor 032 has no lift of the same length.
Its actual lift 0432 illustrates why one needs expansion. -/
def old : Fin 3 → Path (Fin 5) :=
  ![.step 0 (.step 1 (.last 2)),.step 0 (.step 4 (.last 3)),.step 3 (.last 2)]
def keep (v : Fin 5) := v != 4

theorem longer_lift :
    let T := Set.range old
    let U := Shadow.project T keep
    let q : List (Fin 5) := [0,3,2]
    ShadowSafe T old id ∧ old 0 ∈ U ∧ q ≠ (old 0).nodes ∧
    q.head? = (old 0).nodes.head? ∧ q.getLast? = (old 0).nodes.getLast? ∧
    q.IsChain (AdjacentIn U) ∧
    ([0,4,3,2] : List (Fin 5)).IsChain (AdjacentIn T) ∧
    ([0,4,3,2] : List (Fin 5)).filter keep = q ∧
    ¬ ∃ w : List (Fin 5), w.IsChain (AdjacentIn T) ∧ w.filter keep = q ∧
      w.length = q.length := by
  intro T U q
  have hc : Consistent old := by apply certify; decide +kernel
  have hs : ∀ i, (old i).Simple := by unfold Path.Simple; decide +kernel
  have h32 : AdjacentIn T 3 2 := ⟨old 2,⟨2,rfl⟩,[],[],rfl⟩
  have h03 : ¬ AdjacentIn T 0 3 := by
    rintro ⟨p,⟨i,rfl⟩,h⟩
    obtain ⟨t,hp,hq⟩ := infix_iff_prefix_suffix.mp h
    have he : [0,3] ∈ pieces (old i).nodes :=
      List.mem_flatMap.mpr ⟨t,(mem_tails _ _).mpr hq,(mem_inits _ _).mpr hp⟩
    exact (by decide +kernel : ∀ j, [0,3] ∉ pieces (old j).nodes) i he
  refine ⟨Shadow.identity_safe hs hc,⟨old 0,⟨0,rfl⟩,rfl⟩,by decide,rfl,rfl,?_,?_,rfl,?_⟩
  · apply isChain_cons_cons.mpr
    refine ⟨⟨.step 0 (.last 3),⟨old 1,⟨1,rfl⟩,rfl⟩,[],[],rfl⟩,?_⟩
    exact isChain_cons_cons.mpr ⟨⟨old 2,⟨old 2,⟨2,rfl⟩,rfl⟩,[],[],rfl⟩,by simp⟩
  · exact isChain_cons_cons.mpr ⟨⟨old 1,⟨1,rfl⟩,[],[3],rfl⟩,
      isChain_cons_cons.mpr ⟨⟨old 1,⟨1,rfl⟩,[0],[],rfl⟩,isChain_cons_cons.mpr ⟨h32,by simp⟩⟩⟩
  · rintro ⟨w,hw,hf,hl⟩
    have he : q = w := (hf ▸ (filter_sublist (l := w) (p := keep)) : q <+ w).eq_of_length hl.symm
    rw [← he] at hw
    exact h03 (isChain_cons_cons.mp hw).1

end UniqueShortestPaths.FiniteSteps
end
