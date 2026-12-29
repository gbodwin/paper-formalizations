import PathDiscrepancy.FairSigns
import PathDiscrepancy.EdgeProof

/-! §§5.2–5.3. For any valid cover count the proportion of seeds resulting
in failure on at least one row. Both estimates concern the actual coloring. -/
namespace PathDiscrepancy
open Finset
universe u
variable {V : Type u} [DecidableEq V] {P C : Finset (List V)} {Y U : Finset V} {k : ℕ}

theorem Cover.vertex_paint (tail : UniformTail.{u}) (h : Cover P Y k C)
    (hc : Contiguous P) (cap : C.card ≤ k) (r : ℕ) :
    ∃ paint : Seed (C.disjSum Y) → V → Bool,
      2^r * (failures (C.disjSum Y) P
        (fun b p => linearAnswer Y p.toFinset (paint b)) (4*k*r)).card ≤
      2 * P.card * 2^(C.disjSum Y).card := by
  classical
  have alt : ∀ b ∈ C, ∃ c : V → Bool, alternating c b :=
    fun b hb => hasAlternation b (h.lengths hc b hb).1
  choose! d hd using alt
  have incl : ∀ p ∈ P, blockTerms C Y p ⊆ C.disjSum Y :=
    fun _ _ => disjSum_mono Subset.rfl (sdiff_subset.trans inter_subset_left)
  have bound : ∀ p ∈ P, ∀ x ∈ blockTerms C Y p, |coeff d p x| ≤ 1 := by
    intro p hp x hx
    cases x with
    | inl b =>
      have hb : b ∈ C := by simpa [blockTerms] using hx
      exact (h.phase hc _ hb _ hp _ (hd _ hb)).1
    | inr x => simp [coeff]
  choose paint expand using fun b : Seed (C.disjSum Y) =>
    h.expand hc d (extendSeed (C.disjSum Y) b)
  refine ⟨paint,uniform_union tail _ P _ _ _ expand incl bound r _ ?_⟩
  intro p hp
  apply Nat.mul_le_mul_right
  rw [blockTerms,card_disjSum]
  have := h.remainder p hp
  omega

namespace Edges
theorem edge_paint (tail : UniformTail.{u}) (h : Cover P U k C) (hc : Undirected P)
    (sub : ∀ q ∈ P, q.toFinset ⊆ U) (cap : C.card ≤ k)
    (budget : ∀ q ∈ P, (leftover q U C).card ≤ k + 2 * C.card)
    (r : ℕ) (R : Finset (Sym2 V)) (real : R ⊆ ground P) :
    ∃ paint : Seed (C.disjSum R) → Sym2 V → Bool,
      2^r * (failures (C.disjSum R) P
        (fun b q => linearAnswer R (row q) (paint b)) (8*k*r)).card ≤
      2 * P.card * 2^(C.disjSum R).card := by
  classical
  have alt : ∀ b ∈ C, ∃ c : Sym2 V → Bool, alternating c (retain R (edges b)) :=
    fun b hb => hasAlternation _ ((simple (h.lengths hc.1 b hb).1).filter _)
  choose! d hd using alt
  have incl : ∀ q ∈ P, terms C R q ⊆ C.disjSum R :=
    fun _ _ => disjSum_mono Subset.rfl (sdiff_subset.trans inter_subset_left)
  have bound : ∀ q ∈ P, ∀ x ∈ terms C R q, |weight d R q x| ≤ 1 := by
    intro q hq x hx
    cases x with
    | inl b =>
      have hb : b ∈ C := by simpa [terms] using hx
      have seg := bundle_interval hc R real b q (h.lengths hc.1 _ hb).1 hq
        (h.segment hc.1 _ hb _ hq)
      exact (alternatingBound _ _ (List.IsChain.infix (hd b hb) seg)).1
    | inr x => simp [weight]
  choose paint expand' using fun b : Seed (C.disjSum R) =>
    expand h hc d (extendSeed (C.disjSum R) b) R
  refine ⟨paint,uniform_union tail _ P _ _ _ expand' incl bound r _ ?_⟩
  intro q hq
  apply Nat.mul_le_mul_right
  rw [terms,card_disjSum]
  have bd := (outside h hc hq (sub _ hq)).trans (budget q hq)
  have small : ((R ∩ row q) \ ground C).card ≤ (row q \ ground C).card :=
    card_le_card (sdiff_subset_sdiff inter_subset_right Subset.rfl)
  omega

end Edges
end PathDiscrepancy
