import VFTSpanners.Distance
import VFTSpanners.Moore

noncomputable section
namespace PolynomialVFT
open SimpleGraph Finset VFTSpanners
open scoped ENNReal
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V]

abbrev Labels (V : Type) := Finset (Sym2 V)
abbrev Test (V : Type) := Labels V → Sym2 V → Prop

/-- Sorted heaviest first, processed from the tail. -/
def run (T : Test V) : List (Sym2 V) → Labels V
  | [] => ∅
  | e :: l => let E := run T l; if T E e then insert e E else E

def before (T : Test V) (d : Sym2 V) : List (Sym2 V) → Labels V
  | [] => ∅
  | e :: l => if d = e then run T l else before T d l

omit [DecidableEq V] in
def Inside (S : Finset V) {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :=
  ∀ x ∈ p.support, x ∈ S

def Reach (t : ℕ) (S : Finset V) (E : Labels V) (e : Sym2 V) :=
  ∃ u v, s(u,v) = e ∧ ∃ p : (edgeGraph E).Walk u v, Inside S p ∧ p.length ≤ t

def Votes (t : ℕ) (S : Finset V) (E : Labels V) (e : Sym2 V) :=
  e.toFinset ⊆ S ∧ ¬ Reach t S E e

theorem subset_run (T : Test V) (l : List (Sym2 V)) : run T l ⊆ l.toFinset := by
  induction l with
  | nil => simp [run]
  | cons e l ih =>
    rw [run, List.toFinset_cons]
    split
    · exact insert_subset_insert _ ih
    · exact ih.trans (subset_insert _ _)

theorem at_step {T : Test V} {l : List (Sym2 V)} (hn : l.Nodup) {e : Sym2 V}
    (he : e ∈ l) :
    before T e l ⊆ run T l ∧ (e ∈ run T l ↔ T (before T e l) e) := by
  induction l with
  | nil => simp at he
  | cons d l ih =>
    obtain ⟨hd,hn⟩ := List.nodup_cons.mp hn
    rw [run, before]
    by_cases h : e = d
    · subst d
      have hm : e ∉ run T l := fun h => hd (List.mem_toFinset.mp (subset_run T l h))
      split_ifs <;> simp_all
    · obtain ⟨hh,hiff⟩ := ih hn ((List.mem_cons.mp he).resolve_left h)
      simp only [h, ↓reduceIte]
      split
      · exact ⟨hh.trans (subset_insert _ _), by simpa [h]⟩
      · exact ⟨hh,hiff⟩

theorem earlier {T : Test V} {w : Sym2 V → ℝ} {l : List (Sym2 V)}
    (hs : l.Pairwise (fun e d => w d ≤ w e)) {e d : Sym2 V}
    (hd : d ∈ before T e l) : w d ≤ w e := by
  induction l with
  | nil => simp [before] at hd
  | cons a l ih =>
    obtain ⟨h,hs⟩ := List.pairwise_cons.mp hs
    rw [before] at hd
    split at hd
    · subst a
      exact h d (List.mem_toFinset.mp (subset_run T l hd))
    · exact ih hs hd

/-- A short hop walk in the sampled prefix is cheap in the original weights. -/
theorem votes_of_failure {w : Sym2 V → ℝ} {E : Labels V} {e : Sym2 V}
    {t f : ℕ} (hw : 0 ≤ w e) (hs : ∀ d ∈ E, w d ≤ w e)
    (h : ¬ Covered (edgeGraph E) w t f e) :
    ∃ F : Finset V, F.card ≤ f ∧ Disjoint F e.toFinset ∧
      ∀ S : Finset V, e.toFinset ⊆ S → Disjoint F S → Votes t S E e := by
  obtain ⟨F,hF,hend,hbad⟩ := not_covered_witness h
  refine ⟨F,hF,disjoint_left.mpr (fun x hx he => hend x hx (by simpa using he)),?_⟩
  intro S hS hdis
  refine ⟨hS,?_⟩
  rintro ⟨u,v,he,p,hp,hl⟩
  have hcost := walkWeight_le w p (w e) (fun d hd =>
    hs d ((mem_edgeGraph _ _).mp (p.edges_subset_edgeSet hd)).1)
  have ht : (p.length : ℝ) ≤ t := by exact_mod_cast hl
  exact (hbad u v he p (fun x hx hxF => disjoint_left.mp hdis hxF (hp x hx))).not_ge
    (hcost.trans (mul_le_mul_of_nonneg_right ht hw))

variable [Fintype V]

def output (G : SimpleGraph V) (w : Sym2 V → ℝ) (T : Test V) :=
  edgeGraph (run T (greedyInput G w))

def Stretch (G H : SimpleGraph V) (w : Sym2 V → ℝ) (t f : ℕ) :=
  H ≤ G ∧ ∀ F : Finset V, F.card ≤ f → ∀ u v,
    faultDistance H w F u v ≤ (t : ℝ≥0∞) * faultDistance G w F u v

theorem greedy_step (G : SimpleGraph V) (w : Sym2 V → ℝ) (T : Test V)
    {e : Sym2 V} (he : e ∈ G.edgeSet) :
    before T e (greedyInput G w) ⊆ run T (greedyInput G w) ∧
    (e ∈ run T (greedyInput G w) ↔ T (before T e (greedyInput G w)) e) :=
  at_step ((greedyInput_perm G w).nodup_iff.mpr G.edgeFinset.nodup_toList)
    ((mem_greedyInput G w e).mpr (mem_edgeFinset.mpr he))

theorem input_mem {G : SimpleGraph V} {w : Sym2 V → ℝ} {T : Test V}
    {e : Sym2 V} (he : e ∈ run T (greedyInput G w)) : e ∈ G.edgeSet :=
  mem_edgeFinset.mp ((mem_greedyInput G w e).mp
    (List.mem_toFinset.mp (subset_run _ _ he)))

theorem label_eq (G : SimpleGraph V) (w : Sym2 V → ℝ) (T : Test V) :
    (output G w T).edgeFinset = run T (greedyInput G w) := by
  ext e
  rw [mem_edgeFinset, output, mem_edgeGraph]
  exact and_iff_left_of_imp (fun he => G.not_isDiag_of_mem_edgeFinset
    (mem_edgeFinset.mpr (input_mem he)))

theorem stretch_of_test (G : SimpleGraph V) (w : Sym2 V → ℝ) (T : Test V)
    (t f : ℕ) (ht : 1 ≤ t) (hw : ∀ e, 0 ≤ w e)
    (h : ∀ e ∈ G.edgeSet, ¬ Covered (edgeGraph (before T e (greedyInput G w))) w t f e →
      T (before T e (greedyInput G w)) e) :
    Stretch G (output G w T) w t f := by
  have hg : output G w T ≤ G :=
    edgeSet_subset_edgeSet.mp fun _ he => input_mem ((mem_edgeGraph _ _).mp he).1
  refine ⟨hg, IsVFTSpanner.distance_le (covered_edges_spanner hg ?_) ht⟩
  intro e he
  obtain ⟨hsub,heq⟩ := greedy_step G w T he
  by_cases hc : Covered (edgeGraph (before T e (greedyInput G w))) w t f e
  · exact covered_mono (edgeGraph_mono hsub) hc
  · apply covered_of_mem ht hw
    rw [← mem_edgeFinset, label_eq]
    exact heq.mpr (h e he hc)

end PolynomialVFT
