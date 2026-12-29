import KeyFinish
namespace GraphRegularity.Gate.Key.Finish
open Finset Machine TableRun
variable {n r B D : ℕ} {w : DistQ n} (C : Fin r → Cut (Fin n)) (m b : Bool)
theorem fullList (n : ℕ) : (vs n).toFinset = univ := by ext; simp [vs]
def time (n r B D : ℕ) := setup n r B D + Run.duration n (Join.cap n D r)
def graph (g : Fin n → Fin n → Bool) := Edges.matrix g (vs n) (vs n)
def victor (g : Fin n → Fin n → Bool) (L : List (Finset (Fin n))) :=
  (scan (graphQ g) (halves m n) b L).1
theorem execute [NeZero n] (h : Input B D w) (t : Dynamic.Tree (Fin n)) (hv : Dynamic.Valid t)
    (g : Fin n → Fin n → Bool) :
    let T := victor m b g (build w C D t).1
    (Trace.advance (step m b))^[time n r B D] (start C w B D t (graph g)) =
      over C w B D (.done (graph g) (halves m n T.card) (mask (vs n) T)) := by
  intro T
  have q := Run.close (vs n) (List.nodup_finRange _) (fullList _) g m b (build w C D t).1
  dsimp only at q
  rw [show (vs n).length = n by simp [vs]] at q
  have z := (q.mono (Run.durationMono n (count C w D t))).lift (g := step m b)
    (over C w B D) (by intro i j e; simp only [over,step,e,Option.map_some])
  exact ((prepare C m b h t hv (graph g)).trans z).run rfl

theorem member (g : Fin n → Fin n → Bool) (L : List (Finset (Fin n))) :
    victor m b g L ∈ L ∨ victor m b g L = ∅ := by
  unfold victor
  induction L with
  | nil => exact .inr rfl
  | cons X L ih =>
    rw [scan,List.mem_cons]
    dsimp only
    unfold TableRun.pick
    split_ifs <;> simp_all <;> tauto

theorem optimum (g : Fin n → Fin n → Bool) {d : Fin n → ℝ}
    (hw : ∀ i, (w i:ℝ) = d i) (hd : ∀ i, 0 < d i)
    (t : Dynamic.Tree (Fin n)) (hv : Dynamic.Valid t) (D : ℕ) :
    let L := (build w C D t).1
    let T := victor m b g L
    T ∈ L ∧ ∀ S ∈ L, halves m n S.card →
      halves m n T.card ∧ DPTime.qScore (graphQ g) S b ≤ DPTime.qScore (graphQ g) T b := by
  intro L T
  refine ⟨?_,scan_ok _ _ _ L⟩
  rcases member m b g L with e | e
  · exact e
  obtain ⟨X,hx,hz,_⟩ := cover w hw hd C D t hv ∅
  have eq : X = ∅ := by simpa using hz
  rw [show T = ∅ from e,← eq]
  exact hx
end GraphRegularity.Gate.Key.Finish
