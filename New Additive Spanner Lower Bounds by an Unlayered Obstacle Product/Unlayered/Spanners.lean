import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

/-! Unweighted graph conventions and the deductions of the introductory
lower bounds from the quantitative ones. Errors are natural numbers.
All thresholds are stated without real roots or floating-point arithmetic. -/

namespace Unlayered
open scoped ENat
open SimpleGraph
variable {V : Type*}

/-- Definition 1 for integer factors. Disconnected pairs impose no constraint. -/
def Multiplicative (G H : SimpleGraph V) (k : ℕ) : Prop :=
  H ≤ G ∧ ∀ s t, G.Reachable s t → H.edist s t ≤ k * G.edist s t

/-- Definition 2. -/
def Additive (G H : SimpleGraph V) (k : ℕ) : Prop :=
  H ≤ G ∧ ∀ s t, H.edist s t ≤ G.edist s t + k

/-- Definition 3 (v2). -/
def PairwiseAdditive (G H : SimpleGraph V) (P : Finset (V × V)) (k : ℕ) : Prop :=
  H ≤ G ∧ ∀ p ∈ P, H.edist p.1 p.2 ≤ G.edist p.1 p.2 + k

theorem allPairs [Fintype V] {G H : SimpleGraph V} {k : ℕ} :
    Additive G H k ↔ PairwiseAdditive G H Finset.univ k := by
  simp [Additive, PairwiseAdditive]

theorem monotonePairs {G H : SimpleGraph V} {P Q : Finset (V × V)} {k l : ℕ}
    (h : PairwiseAdditive G H Q k) (hp : P ⊆ Q) (hk : k ≤ l) :
    PairwiseAdditive G H P l :=
  ⟨h.1, fun p hq => (h.2 p (hp hq)).trans (add_le_add_right (ENat.natCast_le_natCast.mpr hk) _)⟩

noncomputable def edges [Fintype V] (G : SimpleGraph V) : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset

/-- A walk in G is enough as a reference. H may disconnect the endpoints. -/
theorem lower_edist {G H : SimpleGraph V} {s t : V} (p : G.Walk s t) (d : ℕ)
    (h : ∀ q : H.Walk s t, p.length + d ≤ q.length) :
    G.edist s t + d ≤ H.edist s t := by
  by_cases ht : H.edist s t = ⊤
  · rw [ht]; exact le_top
  obtain ⟨q,hq⟩ := exists_walk_of_edist_ne_top ht
  rw [← hq]
  refine (add_le_add_left p.edist_le (d : ℕ∞)).trans ?_
  rw [← ENat.natCast_add, ENat.natCast_le_natCast]
  exact h q

/-- An additive guarantee strictly smaller than a witnessed gap is impossible. -/
theorem incompatible {G H : SimpleGraph V} {s t : V} {d k : ℕ}
    (hr : G.Reachable s t) (hg : G.edist s t + d ≤ H.edist s t)
    (ha : H.edist s t ≤ G.edist s t + k) : d ≤ k := by
  obtain ⟨p,hp⟩ := hr.exists_walk_length_eq_edist
  have h := hg.trans ha
  rw [← hp, ← ENat.natCast_add, ← ENat.natCast_add, ENat.natCast_le_natCast] at h
  omega

abbrev Graph (n : ℕ) := SimpleGraph (Fin n)

def Gap {n : ℕ} (G H : Graph n) (P : Finset (Fin n × Fin n)) (d : ℕ) :=
  ∃ p ∈ P, G.Reachable p.1 p.2 ∧ G.edist p.1 p.2 + d ≤ H.edist p.1 p.2

def Hard {n : ℕ} (G : Graph n) (P : Finset (Fin n × Fin n)) (c d : ℕ) :=
  ∀ H : Graph n, H ≤ G → (edges H).card ≤ c*n → Gap G H P d

def Theorem5 : Prop :=
  ∃ A C : ℕ, ∀ c ≥ C, ∀ N : ℕ, ∃ n ≥ N, ∃ (G : Graph n) (d : ℕ),
    n ≤ (A*c^80*d)^7 ∧ Hard G Finset.univ c d

def Theorem6 : Prop :=
  ∃ C : ℕ, ∀ c ≥ C, ∃ B : ℕ, ∀ N : ℕ, ∃ n ≥ N, ∃ (G : Graph n)
    (P : Finset (Fin n × Fin n)), n ≤ B*P.card^2 ∧ P.card^2 ≤ B*n ∧ Hard G P c c

def SubSeventh (k : ℕ → ℕ) :=
  ∀ B : ℕ, ∃ N : ℕ, ∀ n ≥ N, (B * k n)^7 < n

def SuperRoot (p : ℕ → ℕ) :=
  ∀ B : ℕ, ∃ N : ℕ, ∀ n ≥ N, B*n < (p n)^2

def Theorem2 : Prop :=
  ∀ (k : ℕ → ℕ), SubSeventh k → ∀ b N : ℕ, ∃ n ≥ N, ∃ G : Graph n,
    ∀ H : Graph n, (edges H).card ≤ b*n → ¬ Additive G H (k n)

def Theorem4 : Prop :=
  ∀ k : ℕ, ∀ p : ℕ → ℕ, SuperRoot p → (∀ n, p n ≤ n*n) →
    ∀ b N : ℕ, ∃ n ≥ N, ∃ (G : Graph n) (P : Finset (Fin n × Fin n)), P.card = p n ∧
      ∀ H : Graph n, (edges H).card ≤ b*n → ¬ PairwiseAdditive G H P k

theorem two_of_five (h : Theorem5) : Theorem2 := by
  obtain ⟨A,C,h⟩ := h
  intro k hk b N
  let c := max C b
  obtain ⟨M,hM⟩ := hk (A*c^80)
  obtain ⟨n,hn,G,d,hd,hh⟩ := h c (le_max_left ..) (max M N)
  refine ⟨n, le_trans (le_max_right ..) hn, G, ?_⟩
  intro H he ha
  obtain ⟨p,_,hr,hg⟩ := hh H ha.1 (he.trans (Nat.mul_le_mul_right n (le_max_right ..)))
  have hdk := incompatible hr hg (ha.2 _ _)
  have hbad := hM n (le_trans (le_max_left ..) hn)
  exact (not_lt_of_ge (hd.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hdk) 7))) hbad

theorem four_of_six (h : Theorem6) : Theorem4 := by
  obtain ⟨C,h⟩ := h
  intro k p hp hcap b N
  let c := max C (max b (k+1))
  obtain ⟨B,hB⟩ := h c (le_max_left ..)
  obtain ⟨M,hM⟩ := hp B
  obtain ⟨n,hn,G,P,_,hs,hh⟩ := hB (max M N)
  have hle : P.card ≤ p n := by
    by_contra! hlt
    exact (not_lt_of_ge (Nat.pow_le_pow_left hlt.le 2)) (hs.trans_lt (hM n (by omega)))
  obtain ⟨Q,hPQ,_,hQ⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ P) hle
    (by simpa [Fintype.card_prod] using hcap n)
  refine ⟨n, by omega, G, Q, hQ, ?_⟩
  intro H he ha
  have hbc : b ≤ c := by unfold c; omega
  obtain ⟨q,hq,hr,hg⟩ := hh H ha.1 (he.trans (Nat.mul_le_mul_right n hbc))
  have hck := incompatible hr hg (ha.2 _ (hPQ hq))
  unfold c at hck
  omega

end Unlayered
