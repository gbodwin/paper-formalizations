import Repair.Grid
namespace Directed.Difference
open Finset Potential Maker Ties Adaptive
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
  {P : Finset (Pair V)} {U : Finset V} {w : Family V} {B : ℚ} {L : ℕ}

attribute [local instance] ordering
omit [Fintype V] in
theorem coeff (h : Whole L B) (a b : V) :
    ∀ i j, Whole L (matrix G U a b B i j) := by
  have e : Whole L (-1) := by simpa using (Whole.zero (L:=L)).sub Whole.one
  rintro (_|x|x) (_|y|y) <;> simp only [matrix,limit]
  all_goals repeat' first | exact Whole.one | exact Whole.zero | exact h.four |
    exact Whole.one.add h.four | exact e | split

theorem solve_whole (h : Whole L B) (a b : V) {z : Col V → ℚ}
    (u : ∀ i, Whole L (price z i)) (q : ∀ i, Whole L (potential z i)) :
    ∀ i, Whole L (price (solve G U a b B z) i) := by
  have m : ∀ i, Whole L (encode (price z) (potential z) i) := by
    rintro (_|x|x)
    · exact Whole.zero
    · exact q x
    exact (q x).add (u x)
  have e := stays (coeff G (U:=U) h a b) m (jobs V)
  exact fun i => (e (post i)).sub (e (pre i))

theorem proposal (past : List (Finset V)) (log : Log V) (h : Whole L B)
    (v : OK G P U (real w) B) (hb : (0:ℝ) ≤ B)
    (g : ∀ j ∈ P, ∀ i ∈ U, Whole L (w j i)) :
    ∀ j ∈ P, ∀ i, Whole L (propose (policy G) past log P U w B j i) := by
  intro j hj i
  let p : ↥P := ⟨j,hj⟩
  let u := Maker.seed U (w j)
  have seed := Poly.feasible_seed (v.nn p) (v.cap p) (v.far p) hb
  have start : Cover G U j.1 j.2 B u := (paths_iff ..).mp seed
  have m (k) : Whole L (u k) := by
    unfold u Maker.seed; split
    next hk => exact g j hj k hk
    exact Whole.zero
  have r (k) : Whole L (restore U u k) := by
    unfold restore; split
    · exact m k
    exact Whole.one
  have d (k) : Whole L (Program.metric G (restore U u) j.1 k) := by
    rcases Program.metric_spec G (restored (U:=U) start.lo) j.1 k with e|⟨S,_,e⟩
    · rw [e]; exact Whole.one
    rw [e]
    exact Whole.sum S (fun x _ => r x)
  have sol := solve_whole G (U:=U) (z:=Potential.extend G U j.1 u) h j.1 j.2 m d i
  unfold propose restore
  split
  · exact sol
  exact Whole.one
end Directed.Difference
