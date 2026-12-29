import PathDiscrepancy.PaletteSum

/-! Uniform trial bounds for explicit labelings on vertex and edge restrictions. -/
namespace PathDiscrepancy
open Finset
universe u
variable {V : Type u} [DecidableEq V]
variable {P C : Finset (List V)} {Y : Finset V} {k : ℕ}

variable {U : Finset V}

def vertexColor (C : Finset (List V)) (Y : Finset V) (b : Seed (C.disjSum Y)) : V → Bool :=
  palette C List.toFinset (fun p x => phaseAt x p) (extendSeed _ b)

theorem Cover.vertex_trial (tail : UniformTail.{u}) (h : Cover P Y k C)
    (hc : Contiguous P) (cap : C.card ≤ k) (r : ℕ) :
      2^r * (failures (C.disjSum Y) P
        (fun b p => linearAnswer Y p.toFinset (vertexColor C Y b)) (4*k*r)).card ≤
      2 * P.card * 2^(C.disjSum Y).card := by
  classical
  let d := fun (b : List V) x => phaseAt x b
  have hd : ∀ b ∈ C, alternating (d b) b := fun b hb => phase_alternates (h.lengths hc b hb).1
  have incl : ∀ p ∈ P, blockTerms C Y p ⊆ C.disjSum Y :=
    fun _ _ => disjSum_mono Subset.rfl (sdiff_subset.trans inter_subset_left)
  have bound : ∀ p ∈ P, ∀ x ∈ blockTerms C Y p, |coeff d p x| ≤ 1 := by
    intro p hp x hx
    cases x with
    | inl b =>
      have hb : b ∈ C := by simpa [blockTerms] using hx
      exact (h.phase hc _ hb _ hp _ (hd _ hb)).1
    | inr x => simp [coeff]
  refine uniform_union tail _ P _ _ _ (fun b => h.palette_sum hc d (extendSeed _ b))
    incl bound r _ ?_
  intro p hp
  apply Nat.mul_le_mul_right
  rw [blockTerms,card_disjSum]
  have := h.remainder p hp
  omega

namespace Edges
def edgeColor (C : Finset (List V)) (R : Finset (Sym2 V))
    (b : Seed (C.disjSum R)) : Sym2 V → Bool :=
  palette C row (fun p x => phaseAt x (retain R (edges p))) (extendSeed _ b)

theorem edge_trial (tail : UniformTail.{u}) (h : Cover P U k C) (hc : Undirected P)
    (sub : ∀ q ∈ P, q.toFinset ⊆ U) (cap : C.card ≤ k)
    (budget : ∀ q ∈ P, (leftover q U C).card ≤ k + 2 * C.card)
    (r : ℕ) (R : Finset (Sym2 V)) (real : R ⊆ ground P) :
      2^r * (failures (C.disjSum R) P
        (fun b q => linearAnswer R (row q) (edgeColor C R b)) (8*k*r)).card ≤
      2 * P.card * 2^(C.disjSum R).card := by
  classical
  let d := fun (b : List V) x => phaseAt x (retain R (edges b))
  have hd : ∀ b ∈ C, alternating (d b) (retain R (edges b)) :=
    fun b hb => phase_alternates ((simple (h.lengths hc.1 b hb).1).filter _)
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
  refine uniform_union tail _ P _ _ _ (fun b => palette_sum h hc d (extendSeed _ b) R)
    incl bound r _ ?_
  intro q hq
  apply Nat.mul_le_mul_right
  rw [terms,card_disjSum]
  have bd := (outside h hc hq (sub _ hq)).trans (budget q hq)
  have small : ((R ∩ row q) \ ground C).card ≤ (row q \ ground C).card :=
    card_le_card (sdiff_subset_sdiff inter_subset_right Subset.rfl)
  omega

end Edges
end PathDiscrepancy
