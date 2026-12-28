import RestorableShortestPaths.CoreSpannerTime

/-!
# Distributed additive spanners (Corollary 9)

For one, two and three failures, the powers on the expected edge count
are respectively 2, 3 and 9. The corresponding powers on n are 3, 5
and 17. The high-probability version allows one further logarithmic
factor. Both conclusions apply to the same private-coin program.
-/

namespace RestorableShortestPaths.Distributed.Additive

open Truncated Local Discovery

variable {n m c i D : Nat} {G : Graph (Fin n)} {edge : Fin m → Arc (Fin n)}
  {P : Neighbors n} {o : Fin n}

structure First (G : Graph (Fin n)) (P : Neighbors n) (edge : Fin m → Arc (Fin n))
    (D c i : Nat) : Prop where
  wire : Bandwidth n (c+2)
  time : Runtime n 1 D (coeff 1 c) (elapsed₁ n c i)
  run : OneRun G P edge (2*2^i) c

structure Second (G : Graph (Fin n)) (P : Neighbors n) (edge : Fin m → Arc (Fin n))
    (D c i : Nat) : Prop where
  wire : Channels n (c+2) (delay₂ n (quota n 2 c) (c+2))
  time : Runtime n 2 D (speed₂ n c) (elapsed₂ n c i)
  printed : ∃ z, elapsed₂ n c i ≤ 72*D+z ∧ z^6 ≤ (speed₂ n c*2^3)^6 * n^5
  run : TwoRun G P edge (2*2^i) c

structure Third (G : Graph (Fin n)) (P : Neighbors n) (edge : Fin m → Arc (Fin n))
    (D c i : Nat) : Prop where
  wire : Channels n (c+2) (delay₃ n (quota n 8 c) (c+2))
  time : Runtime n 8 D (speed₃ n c) (elapsed₃ n c i)
  run : ThreeRun G P edge (2*2^i) c

theorem corollary9_one (h : Presentation G (List.ofFn edge)) (hp : Input G P)
    (hn : 2 ≤ n) (hc : Connected G) (hd : Diameter G D)
    (hi : Census G P o D i) (c : Nat) : First G P edge D c i :=
  ⟨bandwidth hn _,runtime₁ hn hi.toBounds (diameter_positive hc hd hn) c,
    success₁ h hp hn hi.bound c⟩

theorem corollary9_two (h : Presentation G (List.ofFn edge)) (hp : Input G P)
    (hn : 2 ≤ n) (hc : Connected G) (hd : Diameter G D)
    (hi : Census G P o D i) (c : Nat) : Second G P edge D c i := by
  obtain ⟨hl,hu,_⟩ := quota_bound hn 2 c
  have ht := runtime₂ hn hi.toBounds (diameter_positive hc hd hn) c
  exact ⟨channels hn hl hu _ _,ht,printed₂ hn ht,success₂ h hp hn hi.bound c⟩

theorem corollary9_three (h : Presentation G (List.ofFn edge)) (hp : Input G P)
    (hn : 2 ≤ n) (hc : Connected G) (hd : Diameter G D)
    (hi : Census G P o D i) (c : Nat) : Third G P edge D c i := by
  obtain ⟨hl,hu,_⟩ := quota_bound hn 8 c
  exact ⟨channels₃ hn hl hu _,runtime₃ hn hi.toBounds (diameter_positive hc hd hn) c,
    success₃ h hp hn hi.bound c⟩

theorem corollary9 (hp : Input G P) (hc : Connected G) (hd : Diameter G D) (c : Nat) :
    (n < 2 ∧ (∀ f, Spanner G (graphOf ∅) f 4) ∧
      (edges (graphOf (∅ : Finset (Arc (Fin n))))).card = 0) ∨
    ∃ o i, o.val = 0 ∧ Census G P o D i ∧
      ∃ m, ∃ edge : Fin m → Arc (Fin n), Presentation G (List.ofFn edge) ∧
        First G P edge D c i ∧ Second G P edge D c i ∧ Third G P edge D c i := by
  by_cases hn : 2 ≤ n
  · let o : Fin n := ⟨0,by omega⟩
    obtain ⟨i,hi⟩ := census hp hc hd hn o
    obtain ⟨m,edge,h⟩ := indexed G
    exact Or.inr ⟨o,i,rfl,hi,m,edge,h,corollary9_one h hp hn hc hd hi c,
      corollary9_two h hp hn hc hd hi c,corollary9_three h hp hn hc hd hi c⟩
  · have ht : n < 2 := by omega
    exact Or.inl ⟨ht,fun f => (tiny_spanner G ht f).1,(tiny_spanner G ht 1).2⟩

end RestorableShortestPaths.Distributed.Additive
