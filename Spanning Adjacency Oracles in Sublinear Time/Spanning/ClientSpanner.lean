import Spanning.ClientBindings
import Spanning.SpannerReal
import Spanning.ScaleFullBits
import Spanning.StageAlways

namespace Spanning.Stage
open Scales Multi Scan GeneralRead Analysis

variable {n : ℕ} {I : Input n} {m : Mode}

def response (m : Mode) (I : Input n) (q : Option (GeneralRead.Code n)) :=
  I.graph.filter fun e => (full m q I e.1 e.2).val

theorem response_eq {q : Option (GeneralRead.Code n)} {H : Graph (Vertex n)}
    (s : H ⊆ I.graph) (h : Checks m I q H) : response m I q = H := by
  ext e
  rw [response,Finset.mem_filter,(h.2 e.1 e.2).1]
  by_cases a : e ∈ I.graph
  · rw [canonical I.simple a,and_iff_right a]
  · exact iff_of_false (fun t => a t.1) (fun t => a (s t))

def queryCost (n : ℕ) := (Nat.clog 2 n+1)*(20*height n+45)+9

theorem query_cost_poly : Poly queryCost :=
  ((logarithm.add (constant 1)).mul (((constant 20).mul height_poly).add (constant 45))).add
    (constant 9)

def adaptive (I : Input n) (m : Mode) (q : Option (GeneralRead.Code n)) :=
  let H := response m I q
  H ⊆ I.graph ∧ Checks m I q H ∧
    Adaptive.Works I H (Adaptive.pair (full m q I) (edgeOnly m q)) (queryCost n)

theorem all_responses (I : Input n) (hn : 2 ≤ n) (m : Mode) (r : ℕ) (z : Seeds I m r) :
    adaptive I m (loop I hn m r z).val := by
  obtain ⟨H,s,a⟩ := loop_answers I hn m r z
  unfold adaptive
  rw [response_eq s a]
  exact ⟨s,a,Adaptive.general a⟩

theorem adaptive_spanners :
    ∃ t e, Poly t ∧ Poly e ∧ Poly queryCost ∧
      ∀ (n : ℕ) (I : Input n) (hn : 2 ≤ n) (m : Mode),
      let T := Seeds I m (base m n)
      let bound := (t n:ℝ)*n*root n 2
      ∃ b : ℕ, (b:ℝ) ≤ bound ∧ Fintype.card T = 2^b ∧
        (∀ z : T, adaptive I m (loop I hn m (base m n) z).val) ∧
        rare (n^92) (fun z : T =>
          let q := loop I hn m (base m n) z
          let H := response m I q.val
          (q.steps:ℝ) ≤ bound ∧ Spanner I.graph H m.stretch ∧
            (H.card:ℝ) ≤ (e n:ℝ)*n*root n (degreePower m)) := by
  refine ⟨_,_,(constant 2).mul general_poly,(constant 2).mul size_poly,query_cost_poly,?_⟩
  intro n I hn m T bound
  have estimate (x : ℕ) (v : x ≤ n*base .three n*multiplier (Nat.clog 2 n)) :
      (x:ℝ) ≤ bound := by
    obtain ⟨p,h⟩ := root_nat (show 1 ≤ n by omega) (show 0 < 2 by decide)
    apply (Nat.cast_le (α := ℝ) |>.mpr v).trans
    unfold bound
    push_cast
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (ceiling_bound hn .three p h) (Nat.cast_nonneg n))
      (Nat.cast_nonneg (multiplier (Nat.clog 2 n)))).trans_eq (by ring)
  obtain ⟨b,v,eq⟩ := full_bits I hn m
  refine ⟨b,estimate _ v,eq,all_responses I hn m _,?_⟩
  apply (fast I hn m).weaken
  intro z ok
  obtain ⟨time,H,a,s,c⟩ := ok
  dsimp only
  rw [response_eq s.1 a]
  refine ⟨estimate _ time,s,?_⟩
  obtain ⟨p,h⟩ := root_nat (show 1 ≤ n by omega) (show 0 < degreePower m by cases m <;> decide)
  apply (Nat.cast_le (α := ℝ) |>.mpr c).trans
  push_cast
  exact (mul_le_mul_of_nonneg_left (ceiling_bound hn m p h)
    (mul_nonneg (Nat.cast_nonneg (coefficient n)) (Nat.cast_nonneg n))).trans_eq (by ring)

end Spanning.Stage
