import Spanning.DriftIter
import Spanning.OutFiniteRequest

namespace Spanning.Out.Drift

section
open Finset
variable {n d M : ℕ}
open Classical in
theorem markov_input (I : Input n) (hn : 2 ≤ n)
    (dp : 0 < d) (cut : 8*Nat.clog 2 n ≤ d) (enough : 2*6*n ≤ d*(M+1)) :
    2*total I d ≤ (pool I.graph d).card*(M+1) :=
  Spanning.Out.markov_input holm_bound I hn dp cut enough
end

section
open Finset
variable {n d M : ℕ}
open Classical in
theorem k_out_tail (I : Input n) (hn : 2 ≤ n) (r : ℕ)
    (dp : 0 < d) (cut : 8*Nat.clog 2 n ≤ d) (enough : 2*6*n ≤ d*(M+1)) :
    let E := tapes (pool I.graph d) r
    2^r*(E.filter fun w => M < (crossing I.graph (combined unionRows w)).card).card ≤
      E.card :=
  Spanning.Out.k_out_tail holm_bound I hn r dp cut enough
end

section
open Finset Shuffle Levels
variable {n d r M : ℕ}
open Classical in
theorem repeated (I : Input n) (hn : 2 ≤ n) (r : ℕ)
    (dp : 0 < d) (cut : 8*Nat.clog 2 n ≤ d) (enough : 2*6*n ≤ d*(M+1)) :
    let E := Spanning.tapes (allTapes I) r
    2^r*(E.filter fun z => ¬Quality I d M z).card ≤ E.card :=
  Spanning.Out.repeated holm_bound I hn r dp cut enough
end

section
open Finset Shuffle Levels Random
variable {n d M : ℕ}
open Classical in
theorem fair (I : Input n) (hn : 2 ≤ n)
    (dp : 0 < d) (cut : 8*Nat.clog 2 n ≤ d) (enough : 2*6*n ≤ d*(M+1)) :
    n^93*(univ.filter fun x : SeedFor I d => ¬Covers I d M (ranks I d x).val).card ≤
      Fintype.card (SeedFor I d) :=
  Spanning.Out.fair holm_bound I hn dp cut enough
end

section
open Finset Shuffle Levels Random
variable {n d M : ℕ}
open Classical in
theorem receive (I : Input n) (hn : 2 ≤ n)
    (dp : 0 < d) (cut : 8*Nat.clog 2 n ≤ d) (enough : 2*6*n ≤ d*(M+1)) :
    n^93*(univ.filter fun x : SeedFor I d => ¬Received I d M x).card ≤
      Fintype.card (SeedFor I d) :=
  Spanning.Out.receive holm_bound I hn dp cut enough
end

section
open Finset Shuffle Adjacency
variable {n d M : ℕ}
  {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K] {ε : K}
open Classical in
theorem alternative
    (I : Input n) (hn : 2 ≤ n) (ep : 0 < ε) (es : ε ≤ 1) :
    let d := request n 8 6 ε
    Polylog readSSS (fun _ a => RAM.Readable a) ∧
    n^93*(univ.filter fun x : SeedFor I d =>
      ¬Good I ε 8 6 (obtainOracle I d x)).card ≤ Fintype.card (SeedFor I d) :=
  Spanning.Out.alternative holm_bound (by decide) I hn ep es
end

section
open Finset Shuffle Random Adjacency
variable {n : ℕ}
  {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K] {ε : K}
open Classical in
theorem alternate_finite
    (I : Input n) (hn : 2 ≤ n) (ep : 0 < ε) (es : ε ≤ 1) :
    let d := request n 8 6 ε
    Polylog readSSS (fun _ a => RAM.Readable a) ∧
    ∃ b : ℕ, (b:K) ≤ (n:K)*rate n 8 6/ε ∧ Fintype.card (SeedFor I d) = 2^b ∧
      n^93*(univ.filter fun x : SeedFor I d =>
        ¬Good I ε 8 6 (obtainOracle I d x)).card ≤ 2^b :=
  Spanning.Out.alternate_finite holm_bound (by decide) I hn ep es
end

section
open Finset Adjacency
variable {n : ℕ}
  {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K] {ε : K}
open Classical in
theorem total_alternative
    (I : Input n) (hn : 2 ≤ n) (ep : 0 < ε) (es : ε ≤ 1) :
    let d := request n 8 6 ε
    Polylog optional (fun _ _ => True) ∧
    (∀ x : SeedFor I d, let q := obtainOracle I d x
      (q.steps:K) ≤ (n:K)*rate n 8 6/ε ∧ (∀ a, q.val = some a → RAM.Readable a) ∧
        Answers (optional n) q.val I (accepted I q.val) ∧ Spans I.graph (accepted I q.val)) ∧
    ∃ b : ℕ, (b:K) ≤ (n:K)*rate n 8 6/ε ∧ Fintype.card (SeedFor I d) = 2^b ∧
      n^93*(univ.filter fun x : SeedFor I d =>
        (1+ε)*n < ((accepted I (obtainOracle I d x).val).card:K)).card ≤ 2^b :=
  Spanning.Out.total_alternative holm_bound (by decide) I hn ep es
end

section
open Finset Sampling.Machine Scales Adjacency
variable {n : ℕ} {ε : ℝ}
open Classical in
theorem finite_request
    (hn : 2 ≤ n) (ep : 0 < ε) (es : ε ≤ 1) :
    ∃ d ≤ 8*Nat.clog 2 n+2*6*(n+1), 8*Nat.clog 2 n ≤ d ∧ 0 < d ∧
    Polylog optional (fun _ _ => True) ∧
    ∀ I : Input n,
      pool I.graph d = pool I.graph (request n 8 6 ε) ∧
      (∀ x : SeedFor I d, let q := obtainOracle I d x
        (q.steps:ℝ) ≤ (n:ℝ)*rate n 8 6/ε ∧ (∀ a, q.val = some a → RAM.Readable a) ∧
          Answers (optional n) q.val I (accepted I q.val) ∧ Spans I.graph (accepted I q.val)) ∧
      (∃ b : ℕ, (b:ℝ) ≤ (n:ℝ)*rate n 8 6/ε ∧ Fintype.card (SeedFor I d) = 2^b) ∧
      1-1/(n:ℝ)^93 ≤ chance (fun x : SeedFor I d =>
        ((accepted I (obtainOracle I d x).val).card:ℝ) ≤ (1+ε)*n) :=
  Spanning.Out.finite_request holm_bound (by decide) hn ep es
end

end Spanning.Out.Drift

