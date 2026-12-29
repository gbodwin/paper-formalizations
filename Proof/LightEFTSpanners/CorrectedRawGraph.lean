import LightEFTSpanners.CorrectedRawRecords
import LightEFTSpanners.SeededGreedy

/-! Interpretation of the validated records. The voting proofs can use any
list with the three fields below. Equal weights need no symbolic perturbation. -/
namespace LightEFTSpanners.Raw
open SimpleGraph LightSpanners
variable {n : ℕ}

def graph (xs : List (Row n)) := edgeGraph (xs.map Row.key).toFinset

def realWeight (xs : List (Row n)) (e : Key n) : ℝ := weight xs e

theorem graph_mem {xs : List (Row n)} (hv : Valid xs) (e : Key n) :
    e ∈ (graph xs).edgeSet ↔ e ∈ xs.map Row.key := by
  simp only [graph,mem_edgeGraph,List.mem_toFinset]
  refine ⟨And.left, fun he => ⟨he,?_⟩⟩
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
  exact fun h => (hv.2.2 r hr).1 (Sym2.mk_isDiag_iff.mp h)

theorem positive {xs : List (Row n)} (hv : Valid xs) (e : Key n)
    (he : e ∈ (graph xs).edgeSet) : 0 < weight xs e := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ((graph_mem hv e).mp he)
  rw [weight_at hv.2.1 hr]
  exact (hv.2.2 r hr).2

theorem real_nonneg {xs : List (Row n)} (hv : Valid xs) (e : Key n) :
    0 ≤ realWeight xs e := by
  unfold realWeight
  exact_mod_cast weight_nonneg hv e

theorem real_pos {xs : List (Row n)} (hv : Valid xs) (e : Key n)
    (he : e ∈ (graph xs).edgeSet) : 0 < realWeight xs e := by
  unfold realWeight
  exact_mod_cast positive hv e he

def Represents (seed : List (Key n)) (Q : SimpleGraph (Fin n)) : Prop :=
  ∀ e, e ∈ seed ↔ e ∈ Q.edgeSet

attribute [local instance] Classical.propDecidable

structure Schedule {V : Type*} [Fintype V] [DecidableEq V] (G Q : SimpleGraph V)
    (w : Sym2 V → ℝ) (l : List (Sym2 V)) : Prop where
  mem : ∀ e, e ∈ l ↔ e ∈ G.edgeFinset ∧ e ∉ Q.edgeFinset
  nodup : l.Nodup
  sorted : l.Pairwise (fun e d => w d ≤ w e)

theorem schedule {xs : List (Row n)} (hv : Valid xs)
    {seed : List (Key n)} {Q : SimpleGraph (Fin n)} (hs : Represents seed Q) :
    Schedule (graph xs) Q (realWeight xs) (candidates xs seed).1 := by
  refine ⟨?_,(prepared_unique hv seed).2,?_⟩
  · intro e
    rw [candidates_mem,hs e,mem_edgeFinset,mem_edgeFinset,graph_mem hv]
  · apply (candidates_sorted hv seed).imp
    intro a b hab
    change (weight xs b : ℝ) ≤ (weight xs a : ℝ)
    exact_mod_cast hab

theorem Schedule.perm {V : Type*} [Fintype V] [DecidableEq V] {G Q : SimpleGraph V}
    {w : Sym2 V → ℝ} {l : List (Sym2 V)} (hl : Schedule G Q w l) :
    l.Perm (input G Q w) := by
  have nd : (greedyInput G w).Nodup :=
    (greedyInput_perm G w).nodup_iff.mpr (Finset.nodup_toList _)
  exact (List.perm_ext_iff_of_nodup hl.nodup (nd.filter _)).mpr
    (fun e => (hl.mem e).trans (mem_input G Q w e).symm)

end LightEFTSpanners.Raw
