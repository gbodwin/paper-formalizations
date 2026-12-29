import PathDiscrepancy.Trials

/-! Propositions 5.9–5.11. Keep the same palette and seed space when
testing a contribution. Select either every retained edge in each block,
or no edge in that block. -/
namespace PathDiscrepancy.Edges
open Finset
universe u
variable {V : Type u} [DecidableEq V]
variable {P C : Finset (List V)} {Y : Finset V} {k : ℕ}

variable {R Z : Finset (Sym2 V)}

theorem piece (tail : UniformTail.{u}) (h : Cover P Y k C) (hc : Undirected P)
    (sub : ∀ q ∈ P, q.toFinset ⊆ Y) (cap : C.card ≤ k)
    (budget : ∀ q ∈ P, (leftover q Y C).card ≤ k + 2 * C.card)
    (r : ℕ) (real : R ⊆ ground P) (part : Z ⊆ R)
    (allOrNone : ∀ b ∈ C, (∀ x ∈ row b, x ∈ R → x ∈ Z) ∨ (∀ x ∈ row b, x ∉ Z)) :
    2^r * (failures (C.disjSum R) P
        (fun b q => linearAnswer Z (row q) (edgeColor C R b)) (8*k*r)).card ≤
      2 * P.card * 2^(C.disjSum R).card := by
  let d := fun (b : List V) x => phaseAt x (retain R (edges b))
  have hd : ∀ b ∈ C, alternating (d b) (retain Z (edges b)) := by
    intro b hb
    rcases allOrNone b hb with full|empty
    · have eq : retain Z (edges b) = retain R (edges b) := by
        apply List.filter_congr
        intro x hx
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        exact ⟨fun h => part h,full x (List.mem_toFinset.mpr hx)⟩
      rw [eq]
      exact phase_alternates ((simple (h.lengths hc.1 b hb).1).filter _)
    have eq : retain Z (edges b) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro x hx eq
      exact empty x (List.mem_toFinset.mpr hx) (of_decide_eq_true eq)
    rw [eq]
    exact .nil
  have incl : ∀ q ∈ P, terms C Z q ⊆ C.disjSum R :=
    fun _ _ => disjSum_mono Subset.rfl (sdiff_subset.trans (inter_subset_left.trans part))
  have bound : ∀ q ∈ P, ∀ x ∈ terms C Z q, |weight d Z q x| ≤ 1 := by
    intro q hq x hx
    cases x with
    | inl b =>
      have hb : b ∈ C := by simpa [terms] using hx
      have seg := bundle_interval hc Z (part.trans real) b q (h.lengths hc.1 _ hb).1 hq
        (h.segment hc.1 _ hb _ hq)
      exact (alternatingBound _ _ (List.IsChain.infix (hd b hb) seg)).1
    | inr x => simp [weight]
  refine uniform_union tail _ P _ _ _ (fun b => palette_sum h hc d (extendSeed _ b) Z)
    incl bound r _ ?_
  intro q hq
  apply Nat.mul_le_mul_right
  rw [terms,card_disjSum]
  have bd := (outside h hc hq (sub _ hq)).trans (budget q hq)
  have small : ((Z ∩ row q) \ ground C).card ≤ (row q \ ground C).card :=
    card_le_card (sdiff_subset_sdiff inter_subset_right Subset.rfl)
  omega

end PathDiscrepancy.Edges
