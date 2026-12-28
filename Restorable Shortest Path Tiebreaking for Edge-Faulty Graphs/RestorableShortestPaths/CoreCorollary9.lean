import RestorableShortestPaths.CoreSampleRate

/-!
# Corollary 9(1), one-fault distributed +4 spanners

Two one-bit attachment rounds and one private-edge setup round precede
the pipelined source broadcasts. All edge decisions below are available
at both endpoints. The explicit bounds are O(n^(3/2) log(n+1)) edges
and O(D + sqrt(n) log(n+1)) rounds for each fixed exponent c.
-/

namespace RestorableShortestPaths.Distributed.Sample

open Local

variable {n m c D : Nat} {G : Graph (Fin n)} {P : Neighbors n}
    {edge : Fin m → Arc (Fin n)}

abbrev Choices (n : Nat) := Mask n (denominator n)

def output (P : Neighbors n) (a : Choices n) (t : Tape n (c+1)) (k : Nat) : Graph (Fin n) :=
  let C := centers a
  let net := setup P t
  let R := live net (distanceSize n (c+1)) C k
  (graphOf (selected R)).join (graphOf (arcs P C 1))

def keep (P : Neighbors n) (a : Choices n) (t : Tape n (c+1)) (k : Nat) (x y : Fin n) : Prop :=
  let C := centers a
  let net := setup P t
  let b := distanceSize n (c+1)
  let R := live net b C k
  (heard net b C y x k = true ∨ y ∈ parents (R x)) ∨
    short (P x) (bit C) 1 = true ∨ short (P y) (bit C) 1 = true ∨
    bit C x = true ∨ bit C y = true

def SpannerOutcome (G : Graph (Fin n)) (P : Neighbors n) (D : Nat)
    (a : Choices n) (t : Tape n (c+1)) : Prop :=
  ∀ k, D + groups n * blocks n c ≤ k →
    let H := output P a t k
    Spanner G H 1 4 ∧ (edges H).card^2 ≤ (12*blocks n c)^2*n^3 ∧
    ∀ x y, G.adj x y → (H.adj x y ↔ keep P a t k x y)

theorem complete (hp : Input G P) (hn : 2 ≤ n) (a : Choices n) (t : Tape n (c+1))
    (ha : Enough G 1 (denominator n) (blocks n c) (groups n) (centers a))
    (ht : Outcome G P D t) : SpannerOutcome G P D a t := by
  intro k hk
  have hk' : D + (centers a).card ≤ k := (Nat.add_le_add_left ha.1 _).trans hk
  obtain ⟨hc,hpres,hend,_⟩ := (ht (centers a)).2 k hk'
  refine ⟨spanner hp hpres,spanner_size hn ?_,?_⟩
  · apply (join_count hp ha _).trans
    have ht' := Nat.mul_le_mul_right n ha.1
    exact Nat.add_le_add_right ((graphOf_count _).trans (hc.trans ht')) _
  · intro x y hxy
    have hx : x ≠ y := fun he => G.loopless (he ▸ hxy)
    simp only [output,Graph.join,hend,endpoint_rule hp hxy,keep]
    rw [and_iff_right hx]

/-- Explicit product-space bound for the two independent private draws.
The failure estimate includes both edge selection and distance quality.
After the three setup rounds the statement holds at every later slot
at or beyond D + (floor(sqrt n)+1) (c+4) (floor(log₂ n)+1). -/
theorem corollary9_one (h : Presentation G (List.ofFn edge)) (hp : Input G P)
    (hn : 2 ≤ n) (hd : Diameter G D) (c : Nat) :
    Bandwidth n (c+1) ∧
    let sorted := fun i => order (edge i)
    let bad := fun z : Choices n × Draws n m (c+1) =>
      ¬ SpannerOutcome G P D z.1 (distribute sorted z.2)
    ∀ [DecidablePred bad], (Finset.univ.filter bad).card * n^c ≤
      (denominator n)^n * (2^drawSize n (c+1))^m := by
  refine ⟨bandwidth hn _,?_⟩
  intro sorted bad _
  classical
  let A := Finset.univ.filter fun a : Choices n =>
    ¬ Enough G 1 (denominator n) (blocks n c) (groups n) (centers a)
  let B := Finset.univ.filter fun t : Draws n m (c+1) =>
    ¬ Outcome G P D (distribute sorted t)
  have ha : A.card*n^(c+1) ≤ Fintype.card (Choices n) := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    exact center_failure G hn c
  have hb : B.card*n^(c+1) ≤ Fintype.card (Draws n m (c+1)) := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    exact (lemma36 h hp hn hd (c+1)).2
  have hs (z : Choices n × Draws n m (c+1)) (hz : z ∈ Finset.univ.filter bad) :
      z.1 ∈ A ∨ z.2 ∈ B := by
    simp only [A,B,Finset.mem_filter,Finset.mem_univ,true_and]
    by_contra! hfail
    exact (Finset.mem_filter.mp hz).2 (complete hp hn z.1 (distribute sorted z.2) hfail.1 hfail.2)
  simpa only [Choices,Mask,Draws,Sample,Fintype.card_fun,Fintype.card_fin] using combine hn ha hb hs

end RestorableShortestPaths.Distributed.Sample
