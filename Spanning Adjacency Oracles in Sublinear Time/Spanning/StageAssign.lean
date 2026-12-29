import Spanning.StageLow

namespace Spanning.Stage
open Scan Multi Finset Shuffle
variable {n l j r : ℕ} {I : Input n} {p : Data n}

/-- The volume and degree table can be shared between every scale.
The dense center loop writes one final optional identifier per vertex. -/
noncomputable def allocate (I : Input n) (l j : ℕ) (a : OrderTape n) (w : Vertex n → ℕ) :
    Memory.CPU.Task (Names n) :=
  if volume I.graph ≤ n*l^2 then
    let t := Price.centers I (l-2*j) w univ.toList
    ⟨install (excluded l j) w t.val,t.steps+12*n+8⟩
  else low I l j a w

theorem allocated (leg : p ∈ domain I l) (j k : ℕ) :
    let q := allocate I l j (clip I l k p).1 p.2.1
    q.val = assign I l j p.1 p.2.1 ∧ q.steps ≤ 27*n+9+33*cost I l j p.2.1 := by
  by_cases h : volume I.graph ≤ n*l^2
  · have u := Price.centers_ok I (l-2*j) p.2.1 univ.toList
    dsimp only at u
    rw [length_toList,card_univ,Fintype.card_fin] at u
    have b := center_price I l j p.2.1
    unfold excluded at b
    simp only [allocate,assign,cost,h,ite_true,u.1,excluded]
    exact ⟨trivial,by omega⟩
  · have u := low_ok (mem_product.mp leg).1 p.2.1 l j
    dsimp only at u
    simp only [allocate,assign,cost,h,ite_false,clip,prefixCount,u.1]
    exact ⟨trivial,by omega⟩

theorem gather_clip {a : OrderTape n} (leg : a ∈ allTapes I) (k : ℕ) :
    let q := Price.collect I k (fun v => (a v).take k) (List.finRange n)
    q.val = Shuffle.ordered I k a ∧ q.steps ≤ 13*n+1+33*(n*k) := by
  have h := Price.gathered I k (fun v => (a v).take k)
  simp only [Shuffle.ordered,sample_short] at h
  exact ⟨h.1,h.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (batch_reads I k leg)) _)⟩

end Spanning.Stage
