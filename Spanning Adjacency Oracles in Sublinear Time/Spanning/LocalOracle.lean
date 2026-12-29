import Spanning.Fraction
import Spanning.Protocol
import Spanning.Shared

/-! Corollary 1.4 in the probe model. The finite tape is common to all
queries. Each invocation uses a fresh copy of the degree and entry tree. -/
namespace Spanning.Random.Port
open Sampling Sampling.Machine Finset State
variable {n : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {ε : K}

def localTree (hn : 2 ≤ n) (L R : ℕ) (a : Tape n L R) (u v : Vertex n) :=
  askPair u v (protocol hn L R a)

theorem local_cost (hn : 2 ≤ n) (L R : ℕ) (a : Tape n L R)
    (u v : Vertex n) (I : Input n) :
    ((localTree hn L R a u v).run I).2 ≤ depth n L R+n+1 := by
  apply le_trans (Tree.cost ..)
  rw [List.length_finRange]

theorem tiny_lca (hn : n < 2) (ep : 0 < ε) (I : Input n) :
    AllPairs I ε (fun _ _ => (Tree.done false : Tree n Bool 0)) := by
  have he : I.graph = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e h
    have lt := I.simple e h
    have b := e.2.isLt
    omega
  refine ⟨I.graph,⟨Finset.Subset.refl _,fun _ _ => Iff.rfl⟩,?_,?_⟩
  · rw [he,card_empty,Nat.cast_zero]
    positivity
  · intro u v
    simp [Tree.run,he]

open Classical in
theorem local_oracle [FloorSemiring K] (hn : 2 ≤ n) (ep : 0 < ε) (es : ε < 1) :
    let L := Nat.clog 2 n
    let R := factor (resolution ε n) L
    Fintype.card (Tape n L R) = 2^(bits n L R) ∧
    (bits n L R : K) ≤ 32768000*n*(L:K)^6/ε ∧
    ((depth n L R+n+1 : ℕ) : K) ≤ 128000*n*(L:K)^4/ε+1 ∧
    ∀ I : Input n,
      (∀ a u v, ((localTree hn L R a u v).run I).2 ≤ depth n L R+n+1) ∧
      (univ.filter fun a => ¬AllPairs I ε (localTree hn L R a)).card * n^95 ≤
        Fintype.card (Tape n L R) := by
  intro L R
  obtain ⟨card,bit,size,ok⟩ := probe_oracle hn ep es
  refine ⟨card,bit,?_,?_⟩
  · rw [Nat.cast_add,Nat.cast_one]
    exact add_le_add_left size _
  intro I
  refine ⟨fun a u v => local_cost hn L R a u v I,?_⟩
  apply fraction _ _ _ (ok I).2
  intro a
  let D := drawsBound n L R (L*99)
  let U := changesBound n L
  let B := (n+L)*(height n+1)
  let T := protocol hn L R a
  change _ ≤ loss I ε D U B (T.run I).1
  rw [← indicator]
  dsimp only
  by_cases h : error I ε D U B (T.run I).1
  · rw [ite_eq_left h]
    split <;> norm_num
  · have s : AllPairs I ε (localTree hn L R a) := answer_all I ε D U B T h
    rw [ite_eq_right h,ite_eq_right (not_not.mpr s)]

end Spanning.Random.Port
