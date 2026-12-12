import OnlineReachabilityPreservers.FullSevenOriginalCenter

/-! Cut after each full group of surviving ranks. Mirroring still uses
the original packed order, including the ranks that were removed. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
variable {I : Type*} [LinearOrder I] [Fintype I]

theorem selected_rank_cuts (len : I → ℕ) (S : ∀ i, Finset (Fin (len i)))
    {width : ℕ} (pos : 0 < width) :
    ∃ selected : Finset (Σ i, Fin (len i)), selected.card ≤ (∑ i, (S i).card)/width ∧
      ∀ cuts, selected ⊆ cuts → ∀ i q, ((S i).filter fun x => rankBlock len cuts i x = q).card ≤ width := by
  classical
  let size (i : I) := (S i).card
  let emb (i : I) : Fin (size i) ≃o ↥(S i) := (S i).orderIsoOfFin rfl
  let lift (c : Σ i, Fin (size i)) : Σ i, Fin (len i) := ⟨c.1,(emb c.1 c.2).val⟩
  refine ⟨(baseRankCuts size width).image lift,card_image_le.trans (baseRankCuts_card size pos),?_⟩
  intro cuts sub i q
  have equal {r s : Fin (size i)} (order : r ≤ s)
      (same : rankBlock len cuts i (emb i r).val = rankBlock len cuts i (emb i s).val) :
      r.val/width = s.val/width := by
    have nondecreasing : r.val/width ≤ s.val/width := Nat.div_le_div_right order
    by_contra different
    have increment : r.val/width + 1 ≤ s.val/width := by omega
    let boundary := (r.val/width + 1)*width
    have low : r.val < boundary := by
      simpa [boundary,Nat.mul_comm] using Nat.lt_mul_div_succ r.val pos
    have high : boundary ≤ s.val := (Nat.le_div_iff_mul_le pos).mp increment
    let c : Fin (size i) := ⟨boundary-1,lt_of_le_of_lt (Nat.sub_le _ _) (high.trans_lt s.isLt)⟩
    have base : (⟨i,c⟩ : Σ j, Fin (size j)) ∈ baseRankCuts size width := by
      have eq : c.val+1 = boundary := by change boundary-1+1 = boundary; omega
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      change (c.val+1)%width = 0 ∧ c.val+1 < size i
      rw [eq]
      exact ⟨Nat.mul_mod_left _ _,high.trans_lt s.isLt⟩
    have rc : r ≤ c := by change r.val ≤ boundary-1; omega
    have cs : c < s := by change boundary-1 < s.val; omega
    exact (rankBlock_lt_of_cut len (i:=i) (r:=(emb i r).val) (c:=(emb i c).val)
      (s:=(emb i s).val) ((emb i).monotone rc) ((emb i).strictMono cs)
      (sub (mem_image_of_mem lift base))).ne same
  let A := (S i).filter fun x => rankBlock len cuts i x = q
  let rank (x : A) := (emb i).symm ⟨x.val,(mem_filter.mp x.property).1⟩
  have inv (x : A) : (emb i (rank x)).val = x.val := by simp [rank]
  let slot (x : A) : Fin width := ⟨(rank x).val%width,Nat.mod_lt _ pos⟩
  have inject : Function.Injective slot := by
    intro x y eq
    have same : rankBlock len cuts i (emb i (rank x)).val =
        rankBlock len cuts i (emb i (rank y)).val := by
      rw [inv,inv,(mem_filter.mp x.property).2,(mem_filter.mp y.property).2]
    have e : (rank x).val/width = (rank y).val/width := by
      rcases le_total (rank x) (rank y) with h|h
      · exact equal h same
      exact (equal h same.symm).symm
    have res : (rank x).val%width = (rank y).val%width := congrArg Fin.val eq
    have restore := Nat.mod_add_div (rank x).val width
    rw [res,e,Nat.mod_add_div] at restore
    have ranks : rank y = rank x := Fin.ext restore
    exact Subtype.ext ((inv x).symm.trans (by rw [← ranks,inv]))
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective slot inject

end OnlineReachabilityPreservers
