import Repair.Network
namespace Directed.Difference
open Finset Potential
variable {V : Type} [LinearOrder V] [Fintype V]
  (G : V → V → Prop) [DecidableRel G] (U : Finset V) (a b : V) (B : ℚ)

def jobs (V : Type) [Fintype V] [LinearOrder V] :=
  ((univ : Finset V).sort (· ≤ ·)).map (fun i => (post i,pre i))

theorem work_score (y : Node V → ℚ) :
    score (jobs V) y = -(∑ i, costOf y i) := by
  have h : (univ : Finset V) = ((univ : Finset V).sort (· ≤ ·)).toFinset := by ext; simp
  rw [h,List.sum_toFinset _ (sort_nodup ..)]
  unfold score jobs
  rw [List.map_map]
  generalize (univ : Finset V).sort (· ≤ ·) = xs
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [List.map_cons,List.sum_cons,ih,Function.comp_apply]
    unfold costOf
    ring

attribute [local instance] ordering

def solve (z : Col V → ℚ) : Col V → ℚ :=
  let y := (optimize (matrix G U a b B) (encode (price z) (potential z)) (jobs V)).1
  combine (costOf y) (labelOf y)

theorem solves (z : Col V → ℚ) (h : Feasible G U a b B z) (hb : 0 ≤ B) :
    let y := solve G U a b B z
    Feasible G U a b B y ∧ ∀ t, Feasible G U a b B t →
      Poly.dot cost t ≤ Poly.dot cost y := by
  have init := forward G U a b B ((Potential.feasible ..).mp h) hb
  obtain ⟨f,e⟩ := optimal init (jobs V)
  refine ⟨(Potential.feasible ..).mpr (backward G U a b B f),?_⟩
  intro t ht
  have q := e _ (forward G U a b B ((Potential.feasible ..).mp ht) hb)
  have m (t : Col V → ℚ) : costOf (encode (price t) (potential t)) = price t := by
    funext i
    simp [costOf,pre,post,encode]
  rw [work_score,work_score,m] at q
  rw [Poly.dot,Poly.dot,objective,objective]
  exact q

def plan (w : V → ℚ) := solve G U a b B (Potential.extend G U a (Maker.seed U w))

def policy : Ties.Policy V := fun _ _ _ A w cap j =>
  (plan G A j.1 j.2 cap (w j),fun _ => 0)

theorem legal : Ties.Legal G (policy G) := by
  rw [Ties.legal_iff]
  intro past log P A w cap v hp j
  have seed := Poly.feasible_seed (v.nn j) (v.cap j) (v.far j) hp
  have start := (paths_iff G A j.val.1 j.val.2 cap _).mp seed
  exact solves G A j.val.1 j.val.2 cap _ (lifted G A j.val.1 j.val.2 start)
    (Rat.cast_nonneg.mp hp)

theorem work (z : Col V → ℚ) :
    queries (matrix G U a b B) (encode (price z) (potential z)) (jobs V) ≤
      Fintype.card V * ((2*Fintype.card V+1)^2+1) := by
  apply (queries_bound _).trans_eq
  simp [jobs,Node,two_mul]
end Directed.Difference
