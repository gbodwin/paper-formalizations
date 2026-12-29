import Spanning.StageFrame
import Spanning.StageFair

namespace Spanning.Stage
open Scan Multi Finset Shuffle
variable {n l j : ℕ} {I : Input n} {a : OrderTape n}

/-- Each row restores the scratch array. Scan visits test one color,
an end marker and a branch, and advance the pointer. -/
def lowRow (I : Input n) (l j : ℕ) (a : OrderTape n) (w : Vertex n → ℕ)
    (v : Vertex n) : Memory.CPU.Task (Option (Vertex n)) :=
  let t := Price.walk I v id 0 l (a v)
  let q := untilCenter (excluded l j) w t.val.out
  ⟨if w v ∉ excluded l j then some v else q.1, t.steps+9*q.2+11⟩

theorem low_row (leg : a ∈ allTapes I) (w : Vertex n → ℕ) (l j : ℕ) (v : Vertex n) :
    let q := lowRow I l j (fun x => (a x).take l) w v
    q.val = probePrefix I l j a w v ∧ q.steps ≤ 33*l+13 := by
  have t := Price.walk_sample I v l ((a v).take l)
  dsimp only at t
  rw [sample_short] at t
  have z := sample_ok (Fintype.mem_piFinset.mp leg v) l
  have q := full_scan (excluded l j) w (sample I v l (a v)).out
  have len : (sample I v l (a v)).out.length ≤ l := by
    rw [z.1,List.length_take]
    exact min_le_left _ _
  simp only [lowRow,t.1,probePrefix]
  rw [z.2.2.1] at t
  exact ⟨trivial,by omega⟩

/-- The array comprehension executes each row once, paying for a loop
and a write. All vertex arrays here include space for missing names. -/
def low (I : Input n) (l j : ℕ) (a : OrderTape n) (w : Vertex n → ℕ) :
    Memory.CPU.Task (Names n) :=
  let f := lowRow I l j a w
  ⟨fun v => (f v).val, 6*n+1+∑ v, (f v).steps⟩

theorem low_ok (leg : a ∈ allTapes I) (w : Vertex n → ℕ) (l j : ℕ) :
    let q := low I l j (fun x => (a x).take l) w
    q.val = probePrefix I l j a w ∧ q.steps ≤ 19*n+1+33*(n*l) := by
  refine ⟨funext (fun v => (low_row leg w l j v).1),?_⟩
  apply le_trans (Nat.add_le_add_left
    (sum_le_sum (s := univ) (fun v _ => (low_row leg w l j v).2)) _)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  exact le_of_eq (by ring)

end Spanning.Stage
