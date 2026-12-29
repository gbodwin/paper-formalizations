import Adaptive
namespace MLWAS.FirstSet
open Finset Correction
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {G : Graph V} {S : Finset V} {T : ℕ → Finset V}
  {L C : ℕ} {f : ℕ → Edges V}

/-- Only jobs at dyadic starts are executed. All other entries of f are irrelevant. -/
def Jobs (G : Graph V) (T : ℕ → Finset V) (L : ℕ) (f : ℕ → Edges V) :=
  ∀ k < depth (height T L), Repair.Result G (Repair.root V) (T (first k)) (f (first k))

theorem installed (h : Antitone T) (hw : 1 ≤ G.W)
    (w : G.W ≤ C * Repair.bits (Fintype.card V)) (tr : Jobs G T L f) :
    Guarantee G h L C f := by
  obtain ⟨g,ok⟩ := traces G T L
  let I := (range (depth (height T L))).image first
  let a := fun i => if i ∈ I then f i else g i
  have all : Trace G T L a := by
    intro i hi
    unfold a
    split
    · rename_i mem
      obtain ⟨k,u,rfl⟩ := mem_image.mp mem
      exact tr k (mem_range.mp u)
    exact ok i hi
  have same : install T L a = install T L f := by
    funext i
    unfold install rounding propagate
    split
    · ext e
      simp only [mem_biUnion]
      apply exists_congr
      intro k
      apply and_congr_right
      intro mem
      have hk : first k ∈ I := mem_image_of_mem first (mem_filter.mp mem).1
      simp only [Function.comp_apply,a,ite_eq_left hk]
    rfl
  have b := accepted h hw w all
  unfold Guarantee at b ⊢
  rwa [same] at b

/-- Integer Theorem 5 with the original first-set denominator, expected total
    vector count and vanishing probability of running forever at each job. -/
theorem theorem_five (G : Graph V) (h : Antitone T) (L : ℕ)
    (hw : 1 ≤ G.W) (w : G.W ≤ C * Repair.bits (Fintype.card V)) :
    (∃ f, Jobs G T L f) ∧
    (∀ f, Jobs G T L f → Guarantee G h L C f) ∧
    (∀ k < depth (height T L), Filter.Tendsto (job G (T (first k))) Filter.atTop (nhds 0)) ∧
    (∑ k ∈ range (depth (height T L)), ∑' i, job G (T (first k)) i) ≤
      (depth (height T L):ℝ)*(2*G.E.card*Repair.cap G G.E.card) := by
  obtain ⟨f,tr⟩ := traces G T L
  exact ⟨⟨f,fun _ hk => tr _ (inside_round hk)⟩,fun _ => installed h hw w,
    fun _ _ => (expected G _).1,total G T L⟩
end
end MLWAS.FirstSet
