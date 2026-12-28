import SparseV1
open SimpleGraph SparseV1
attribute [local instance] Classical.propDecidable

-- Check the statements against expanded contracts, separately from their proofs.
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  (n : ℕ) (card : Fintype.card V = n) (hn : n > 0) (ε : ℝ) (lo : 0 ≤ ε)
include card hn lo
example (hi : ε ≤ 1) :
    ∃ (K : SimpleGraph V) (s r : ℕ),
      (K ≤ G ∧ K.edgeFinset.card ≤ s ∧
        ∀ x y, G.edist x y ≤ K.edist x y ∧ K.edist x y ≤ G.edist x y + r) ∧
      (s : ℝ) ≤ 16*(n : ℝ)^((1:ℝ)+ε) ∧
      (r : ℝ) ≤ 6*(2*(↑(Nat.log 2 n + 1) : ℝ)+8)*(n : ℝ)^((1:ℝ)/2-ε/2) :=
  first_tradeoff G n card hn ε lo hi

example (hi : ε ≤ 1/5) :
    ∃ (E : SimpleGraph V) (s r : ℕ),
      (E.edgeFinset.card ≤ s ∧ (∀ x y, E.Adj x y → G.Reachable x y) ∧
        ∀ x y, G.edist x y ≤ (⨅ p : E.Walk x y, weight G p) ∧
          (⨅ p : E.Walk x y, weight G p) ≤ G.edist x y + r) ∧
      (s : ℝ) ≤ (16+20*(↑(4*(Nat.log 2 (n+1) + 1)) : ℝ)^2)*(n : ℝ)^((1:ℝ)+ε) ∧
      (r : ℝ) ≤ (132*(↑(Nat.log 2 n+1) : ℝ)+562)*(n : ℝ)^((1:ℝ)/3-2*ε/3) :=
  emulator_tradeoff G n card hn ε lo hi

example (hi : ε ≤ 1/4) :
    ∃ (K : SimpleGraph V) (s r : ℕ),
      (K ≤ G ∧ K.edgeFinset.card ≤ s ∧
        ∀ x y, G.edist x y ≤ K.edist x y ∧ K.edist x y ≤ G.edist x y + r) ∧
      (s : ℝ) ≤ (16+48*(↑(4*(Nat.log 2 (n+1) + 1)) : ℝ))*(n : ℝ)^((1:ℝ)+ε) ∧
      (r : ℝ) ≤ (132*(↑(Nat.log 2 n+1) : ℝ)+562)*(n : ℝ)^((2:ℝ)/3-5*ε/3) :=
  second_tradeoff G n card hn ε lo hi

-- Check order of quantification and the two distances for the failure family.
omit card hn lo in
example (p : ℕ) (hp : p=5 ∨ p=4) (C k N : ℕ) :
    ∃ (q B : ℕ) (hq : 5 ≤ q), B*q = q^p ∧ N ≤ B*q ∧
      Rail.EmptyRun B q hq ∧
      (∃ (f : ℕ → Rail.V B q) (x y : Rail.V B q),
        f 0 = x ∧ f (B-1) = y ∧ Track (Rail.input B q) ⊥ f 0 (B-1) ∧
        meet (Rail.strips hq B) (seg f 0 (B-1)) = ∅ ∧
        meet (clean (Rail.cols B q) (Rail.strips hq B)) (seg f 0 (B-1)) = ∅ ∧
        (Rail.input B q).edist x y = ↑(B-1) ∧
        (Rail.base B q).edist x y = ↑(2*(B-1)) ∧
        (⨅ w : (Rail.base B q).Walk x y, weight (Rail.input B q) w) = ↑(2*(B-1))) ∧
      C*(Nat.log 2 (B*q)+1)^k*q < B-1 ∧ C*(Nat.log 2 (B*q)+1)^k < B-1 :=
  Rail.family p hp C k N
#check SparseV1.Original.first_printed
#check SparseV1.Original.emulator_size
#check SparseV1.Original.spanner_size
#check SparseV1.Original.flexible_error
#check SparseV1.Original.lemma_four
#check SparseV1.Original.sampling
#check SparseV1.Original.remainder_family
