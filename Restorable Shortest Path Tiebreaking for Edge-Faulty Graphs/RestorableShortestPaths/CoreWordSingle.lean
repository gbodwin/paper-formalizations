import RestorableShortestPaths.CoreWordAlgorithm

/-!
# Materialized two-source output on the short-word RAM
-/

namespace RestorableShortestPaths.BFS.Word

open Randomized

variable {n m c : Nat} {G : Graph (Fin n)} {edge : Fin m → Arc (Fin n)} {a : Draw n m c}

theorem Success.explicit (ha : Success G edge a) (S : List (Fin n)) :
    materialize (algorithm edge a S) S (List.ofFn edge) =
      S.flatMap fun s => S.flatMap fun t => (List.ofFn edge).map fun e =>
        (s,t,e,some (distance (G.delete e) s t)) := by
  unfold materialize
  apply List.flatMap_congr
  intro s hs
  apply List.flatMap_congr
  intro t ht
  apply List.map_congr_left
  intro e _
  rw [(ha S).1,ite_eq_left ⟨hs,ht⟩]

def SingleSuccess (G : Graph (Fin n)) (edge : Fin m → Arc (Fin n)) (a : Draw n m c) : Prop :=
  ∀ s t : Fin n, let S := [s,t]
    let out := materialize (algorithm edge a S) S (List.ofFn edge)
    out = (S.flatMap fun u => S.flatMap fun v => (List.ofFn edge).map fun e =>
      (u,v,e,some (distance (G.delete e) u v))) ∧
    work edge a S + out.length ≤ budget n m 2 + 4*m

theorem Success.single (ha : Success G edge a) : SingleSuccess G edge a := by
  intro s t
  refine ⟨ha.explicit _,Nat.add_le_add (ha [s,t]).2 ?_⟩
  rw [materialize_length,List.length_ofFn]
  simp only [List.length_cons,List.length_nil]
  omega

/-- The same successful samples also give explicit (four per edge)
reports for every choice of two sources. Here the additional scan is
linear and the total bound is O((m+n) log(n+1)). -/
theorem theorem28_words (h : Presentation G (List.ofFn edge)) (hn : 2 ≤ n)
    (hm : 2*m ≤ n*(n-1)) (c : Nat) :
    let bad := fun a : Draw n m c => ¬ SingleSuccess G edge a
    ∀ [DecidablePred bad], (Finset.univ.filter bad).card * n^c ≤ (2^drawBits n m 1 c)^m := by
  intro bad _
  classical
  apply le_trans _ (theorem29_words h hn hm c).2.2
  apply Nat.mul_le_mul_right
  apply Finset.card_le_card
  intro a ha
  simp only [Finset.mem_filter,Finset.mem_univ,true_and] at ha ⊢
  exact fun hg => ha hg.single

end RestorableShortestPaths.BFS.Word
