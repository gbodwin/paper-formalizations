import RestorableShortestPaths.CoreWindowOutcome

/-!
# Exact finite-tape success guarantees

The mathematical edge presentation indexes the independent private
words. It is used only by the experiment. The processors run the same
local setup as for Lemma 36. Both procedures accept any source bound
1 ≤ σ ≤ n and a bound j for the base pipeline.
-/

namespace RestorableShortestPaths.Distributed.Truncated

open Local

variable {n m c σ D j : Nat} {G : Graph (Fin n)} {edge : Fin m → Arc (Fin n)}
  {P : Neighbors n} {S : Finset (Fin n)}

abbrev Tape₂ (n m c σ : Nat) :=
  Draws n m (c+5) × Draw₂ n c σ (root n σ 2)

abbrev Tape₃ (n m c σ : Nat) :=
  Draws n m (c+5) × Draw₃ n c σ (root n σ 8)

def pipeline (n σ D a : Nat) := D+5*units σ a (root n σ a)

def ordered (edge : Fin m → Arc (Fin n)) := fun i => order (edge i)

def program₂ (P : Neighbors n) (j : Nat) (S : Finset (Fin n)) (t : Tape n (c+5))
    (a : Draw₂ n c σ (root n σ 2)) :=
  build₂ (setup P t) (distanceSize n (c+5)) j S a

def program₃ (P : Neighbors n) (j : Nat) (S : Finset (Fin n)) (t : Tape n (c+5))
    (a : Draw₃ n c σ (root n σ 8)) :=
  build₃ (setup P t) (distanceSize n (c+5)) j S a

def test₂ (P : Neighbors n) (edge : Fin m → Arc (Fin n)) (j : Nat) (S : Finset (Fin n))
    (z : Tape₂ n m c σ) :=
  program₂ (σ := σ) P j S (distribute (ordered edge) z.1) z.2

def test₃ (P : Neighbors n) (edge : Fin m → Arc (Fin n)) (j : Nat) (S : Finset (Fin n))
    (z : Tape₃ n m c σ) :=
  program₃ (σ := σ) P j S (distribute (ordered edge) z.1) z.2

theorem correct₂ (h : Presentation G (List.ofFn edge)) (hp : Input G P)
    (hn : 2 ≤ n) (hd : Diameter G D) (hs : 0 < σ) (hσ : σ ≤ n) (hS : S.card ≤ σ)
    (hj : pipeline n σ D 2 ≤ j) (c : Nat) :
    Usually n c (fun z : Tape₂ n m c σ =>
      Result G S 2 σ 2 edge₂ (test₂ P edge j S z)) := by
  obtain ⟨he,ho⟩ := order_presentation h
  apply Usually.product hn (weights_often he hn (c+1))
  intro a ha
  obtain ⟨ρ,hg,hr,hw⟩ := GoodWeights.scheme ha (edge_cap he)
  have hs' := root_spec hs hσ (show 0 < 2 by decide)
  have hj' : D+3*units σ 2 (root n σ 2) ≤ j := by unfold pipeline at hj;omega
  exact (outcome₂ hg (incoming he ho hp a) hw hd hr hn hs' hS hj' c).mono fun _ h => h.2

theorem correct₃ (h : Presentation G (List.ofFn edge)) (hp : Input G P)
    (hn : 2 ≤ n) (hd : Diameter G D) (hs : 0 < σ) (hσ : σ ≤ n) (hS : S.card ≤ σ)
    (hj : pipeline n σ D 8 ≤ j) (c : Nat) :
    Usually n c (fun z : Tape₃ n m c σ =>
      Result G S 3 σ 8 edge₃ (test₃ P edge j S z)) := by
  obtain ⟨he,ho⟩ := order_presentation h
  apply Usually.product hn (weights_often he hn (c+1))
  intro a ha
  obtain ⟨ρ,hg,hr,hw⟩ := GoodWeights.scheme ha (edge_cap he)
  have hs' := root_spec hs hσ (show 0 < 8 by decide)
  exact (outcome₃ hg (incoming he ho hp a) hw hd hr hn hs' hS hj c).mono fun _ h => h.2.2

end RestorableShortestPaths.Distributed.Truncated
