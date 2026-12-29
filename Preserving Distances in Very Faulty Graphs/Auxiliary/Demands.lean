import Auxiliary.B6
import Auxiliary.Prune
set_option exponentiation.threshold 62000
namespace VeryFaulty.Unit.Appendix
open Finset VeryFaulty.Unit.Appendix.Additive

namespace Core
variable (A : Core)
/-- The demand set is fixed before the subgraph is chosen. -/
noncomputable def P : Edges A.V := by
  classical
  exact (A.S ×ˢ A.T).filter fun z => Walk A.E one z.1 z.2 A.L

theorem cross {g k : ℕ} (h : A.Hard g k) :
    ∀ s ∈ A.S, ∀ t ∈ A.T, Far A.E s t A.L := by
  intro s hs t ht
  obtain ⟨i,_,rfl⟩ := mem_image.mp hs
  obtain ⟨j,_,rfl⟩ := mem_image.mp ht
  exact h.2.1 i j

theorem demands {g k : ℕ} (h : A.Hard g k) :
    A.P ⊆ A.S ×ˢ A.T ∧
    ∀ z ∈ A.P, Walk A.E one z.1 z.2 A.L ∧ Far A.E z.1 z.2 A.L := by
  classical
  refine ⟨filter_subset _ _,?_⟩
  intro z hz
  obtain ⟨pair,p⟩ := mem_filter.mp hz
  obtain ⟨hs,ht⟩ := mem_product.mp pair
  exact ⟨p,A.cross h _ hs _ ht⟩

/-- Every surviving walk must have excess greater than the indicated
real power. A disconnected demand satisfies this bound as well. -/
def Miss (n : ℕ) (H : Edges A.V) :=
  ∃ z ∈ A.P, ∀ a, Walk H one z.1 z.2 a → n < (a-A.L)^30734

theorem gap {g k n : ℕ} (h : A.Hard g k) (larger : n < g^30734)
    (rate : n^20001 ≤ k^20000) {H : Edges A.V} (sub : H ⊆ A.E)
    (small : H.card^20000 < n^20001) : A.Miss n H := by
  classical
  have lt : H.card < k := by
    by_contra! bad; exact small.not_ge (rate.trans (Nat.pow_le_pow_left bad _))
  obtain ⟨i,j,p,far⟩ := h.2.2 _ sub lt
  refine ⟨(A.X i,A.Y j),mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_image_of_mem _ (mem_univ i),mem_image_of_mem _ (mem_univ j)⟩,p⟩,?_⟩
  intro a q
  have := far a q
  exact larger.trans_le (Nat.pow_le_pow_left (by omega) _)

def Conditions (n : ℕ) : Prop :=
  A.n = n ∧ Clean A.E ∧ 0 < A.d ∧ Sized A.d n ∧
  A.S.card = A.d ∧ A.T.card = A.d ∧ Disjoint A.S A.T ∧
  A.P ⊆ A.S ×ˢ A.T ∧
  (∀ z ∈ A.P, Walk A.E one z.1 z.2 A.L ∧ Far A.E z.1 z.2 A.L) ∧
  (∀ s ∈ A.S, ∀ t ∈ A.T, Far A.E s t A.L) ∧
  ∀ H ⊆ A.E, H.card^20000 < n^20001 → A.Miss n H
end Core

theorem at_size {u n : ℕ} (hu : 2^15364+3000000 ≤ u) (hn : u^30734 ≤ n) :
    ∃ A : Core, A.Conditions n := by
  obtain ⟨A,g,k,β,v,d,h,l,r,_,_,_,pos⟩ := build hu hn
  obtain ⟨s,t,dis⟩ := A.terminals
  obtain ⟨sub,pair⟩ := A.demands h
  exact ⟨A,v,h.1,pos,d,s,t,dis,sub,pair,A.cross h,fun _ => A.gap h l r⟩

/-- Lemma B.6, with ε = 1/20000 and δ = 1/30734. A finite threshold
on subgraph size strengthens the little-o condition. -/
theorem lemmaB6 :
    ∃ (G : ℕ → Core) (N : ℕ), (∀ n, (G n).n = n) ∧ ∀ n ≥ N, (G n).Conditions n := by
  let u := 2^15364+3000000
  have ex (n : ℕ) : ∃ A : Core, A.n = n ∧ (u^30734 ≤ n → A.Conditions n) := by
    by_cases h : u^30734 ≤ n
    · obtain ⟨A,ok⟩ := at_size (u := u) le_rfl h
      exact ⟨A,ok.1,fun _ => ok⟩
    exact ⟨Core.empty n,(Core.empty_spec n).1,fun he => (h he).elim⟩
  choose G h using ex
  exact ⟨G,u^30734,fun n => (h n).1,fun n => (h n).2⟩

/-- Integer formulation of o(n^(1+1/20000)) for edge counts. -/
def Sparse (b : ℕ → ℕ) := ∀ c : ℕ, 0 < c → ∃ N, ∀ n ≥ N, (c*b n)^20000 < n^20001

theorem sparse_failure {G : ℕ → Core} {N : ℕ} (ok : ∀ n ≥ N, (G n).Conditions n)
    (H : ∀ n, Edges (G n).V) (sub : ∀ n, H n ⊆ (G n).E)
    (small : Sparse (fun n => (H n).card)) :
    ∃ M, ∀ n ≥ M, (G n).Miss n (H n) := by
  obtain ⟨m,hm⟩ := small 1 (by decide)
  refine ⟨max m N,fun n hn => ?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,cost⟩ := ok n (by omega)
  exact cost _ (sub n) (by simpa using hm n (by omega))
end VeryFaulty.Unit.Appendix
