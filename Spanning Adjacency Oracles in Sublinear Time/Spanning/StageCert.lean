import Spanning.StageAxis

namespace Spanning.Stage
open Finset Multi Color Scan GeneralRead
variable {n r : ℕ} {I : Input n} {m : Mode} {hn : 2 ≤ n} {s : Seeds I m r}

noncomputable def task (I : Input n) (hn : 2 ≤ n) (m : Mode) (r : ℕ) (s : Seeds I m r)
    (i : Indices I m) := run I m (scale_pos hn i) r (rounds n) (s i)

def Verifies (I : Input n) (hn : 2 ≤ n) (m : Mode) (r : ℕ) (s : Seeds I m r)
    (i : Indices I m) (t : Table I.graph m) (a : Layer n) (x : ℕ) :=
  let l := levelAt I m i
  let δ := cutoff I hn m
  let j := rounds n
  let d := deg I.graph
  (task I hn m r s i).val = some a ∧ Valid a ∧
    (∀ u v, (atLayer m a u v (min (d u) (d v))).val = t.accepts d l (key u v)) ∧
    (∀ v, l ≤ d v → t.assigned v = true) ∧
    (r*power m δ)*(t.output l).card ≤ budget m n δ r j ∧
    timely I.graph l j x ∧ (task I hn m r s i).steps ≤ fee n j (2*r*j) x

theorem certificates (h : Success I hn m r s) :
    ∃ (T : Indices I m → Table I.graph m) (a : Indices I m → Layer n) (x : Indices I m → ℕ),
      ∀ i, Verifies I hn m r s i (T i) (a i) (x i) := by
  have each (i : Indices I m) : ∃ t a x, Verifies I hn m r s i t a x := by
    obtain ⟨p,leg,ok,e,b⟩ := run_ok (h i)
    have q := frame_ok leg ok (bounded i)
    exact ⟨logical m r (rounds n) leg,frame I m (levelAt I m i) r (rounds n) p,
      cost I (levelAt I m i) (rounds n) p.2.1,e,q.1,q.2,logical_ready leg ok,
      logical_budget leg ok (rounds_pos hn) (bounded i)
        (lower (cutoff_threshold I.graph hn _) i),time_ok leg (rounds_pos hn) ok,b⟩
  choose T a x done using each
  exact ⟨T,a,x,done⟩

end Spanning.Stage
