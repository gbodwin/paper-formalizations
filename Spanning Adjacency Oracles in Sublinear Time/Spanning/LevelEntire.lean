import Spanning.LevelWorst
import Spanning.LevelResponse

namespace Spanning.Levels
open Finset Scales
variable {n k j A B : ℕ} {I : Input n} {K : Type} [Field K] [LinearOrder K]
  [IsStrictOrderedRing K] [FloorSemiring K] {r ρ : K}

def returned (I : Input n) (q : Option (Index n)) :=
  I.graph.filter fun e => (fullResponse q I e.1 e.2).val

theorem returned_eq {q : Option (Index n)} {H : Graph (Vertex n)} (s : H ⊆ I.graph)
    (a : Answers I q H) : returned I q = H := by
  ext e
  rw [returned,mem_filter]
  by_cases g : e ∈ I.graph
  · have h := (a.2 e.1 e.2).1
    rw [canonical I.simple g] at h
    exact (and_iff_right g).trans h
  · exact iff_of_false (fun t => g t.1) (fun t => g (s t))

theorem every_answer (le : k+1 ≤ n) (z : Toss I k j (counts I j A B)) (u : Requests n) :
    let q := (numerical I k j A B z u).val
    Answers I q (returned I q) ∧ Spanner I.graph (returned I q) (2*(k+1)-1) := by
  obtain ⟨H,s,a,b⟩ := every_result A B z u le
  intro q
  rw [show returned I q = H from returned_eq s a]
  exact ⟨a,b⟩

open Classical in
theorem entire_family {f : ℕ → ℕ} (a : Poly f) :
    ∃ t e N, Poly t ∧ Poly e ∧ ∀ n ≥ N, ∀ (ρ : K), 1 ≤ ρ →
      ∃ A B, Encodes ρ n A B ∧ ∀ (I : Input n) (r : K),
      1 ≤ r → r^(f n+1) = n →
      let j := Nat.clog 2 n*100
      let m := counts I j A B
      let bound := (t n:K)*(n+I.graph.card/ρ)
      ∃ b : ℕ, (b:K) ≤ bound ∧ Fintype.card (Toss I (f n) j m) = 2^b ∧
        (∀ (z : Toss I (f n) j m) (u : Requests n),
          let q := numerical I (f n) j A B z u
          (q.steps:K) ≤ bound ∧ Answers I q.val (returned I q.val) ∧
            Spanner I.graph (returned I q.val) (2*(f n+1)-1)) ∧
        n^93*(univ.filter fun z : Toss I (f n) j m =>
          ∃ u, (e n:K)*(n*r*ρ^2) <
            ((returned I (numerical I (f n) j A B z u).val).card:K)).card ≤ 2^b := by
  obtain ⟨N,u⟩ := (a.add (constant 1)).eventual
  obtain ⟨time,size⟩ := factors_poly a
  refine ⟨_,_,N,time,size,?_⟩
  intro n hn ρ hp
  obtain ⟨large,le⟩ := u n hn
  obtain ⟨A,B,ok⟩ := encoding_exists large hp
  refine ⟨A,B,ok,fun I r hr er => ?_⟩
  intro j m bound
  obtain ⟨⟨b,s,eq⟩,clock⟩ := time_on_all I large hr er hp ok
  refine ⟨b,s,eq,fun z v => ⟨clock z v,every_answer le z v⟩,?_⟩
  apply le_trans _ ((encoded_input ok I large le hr er hp).trans_eq eq)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro z hz
  obtain ⟨mem,v,big⟩ := mem_filter.mp hz
  refine mem_filter.mpr ⟨mem,fun h => ?_⟩
  obtain ⟨_,q,H,yes,ans,span,count⟩ := h v
  rw [yes,returned_eq span.1 ans.answers] at big
  exact (not_lt_of_ge (count.trans (card_scale n (f n) j hr hp))) big

end Spanning.Levels
