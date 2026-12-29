import EpicFail.Clean

noncomputable section
namespace EpicFail.Odd
variable {V : Type*} [DecidableEq V] {H J : Edges V} {d : ℕ}

def vertices (H : Edges V) := H.biUnion Sym2.toFinset

def incident (H : Edges V) (x : V) := H.filter fun e => x ∈ e

def Dense (H : Edges V) (d : ℕ) := ∀ x ∈ vertices H, d < (incident H x).card

def Core (H : Edges V) (r : Sym2 V → ℕ) (d : ℕ) (e : Sym2 V) : Prop :=
  ∃ J ⊆ H, e ∈ J ∧ (∀ a ∈ J, r a ≤ r e) ∧ Dense J d

theorem peel (hn : ∀ J ⊆ H, J.Nonempty → ¬ Dense J d) :
    H.card ≤ (vertices H).card * d := by
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    by_cases h : H.Nonempty
    · have hlow := hn H (Finset.Subset.refl _) h
      unfold Dense at hlow
      push Not at hlow
      obtain ⟨x,hx,hd⟩ := hlow
      let J := H \ incident H x
      have hj : J ⊆ H := Finset.sdiff_subset
      have sub : vertices J ⊆ vertices H :=
        Finset.biUnion_subset_biUnion_of_subset_left _ hj
      have nx : x ∉ vertices J := by
        intro hm
        obtain ⟨e,he,hxe⟩ := Finset.mem_biUnion.mp hm
        obtain ⟨hh,hno⟩ := Finset.mem_sdiff.mp he
        exact hno (Finset.mem_filter.mpr ⟨hh,Sym2.mem_toFinset.mp hxe⟩)
      have js : J ⊂ H := Finset.ssubset_iff_subset_ne.mpr ⟨hj,fun eq => nx (eq.symm ▸ hx)⟩
      have hv := Finset.card_lt_card ((Finset.ssubset_iff_of_subset sub).mpr ⟨x,hx,nx⟩)
      have le := ih J js (fun K hk => hn K (hk.trans hj))
      have step := Nat.mul_le_mul_right d (show (vertices J).card+1 ≤ (vertices H).card from hv)
      rw [Nat.succ_mul] at step
      have split : H.card ≤ J.card + (incident H x).card := Finset.card_le_card_sdiff_add_card
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]; simp

open Classical in
def cores (H : Edges V) (r : Sym2 V → ℕ) (d : ℕ) := H.filter (Core H r d)

theorem retained (r : Sym2 V → ℕ) (d : ℕ) (H : Edges V) :
    H.card ≤ (cores H r d).card + (vertices H).card*d := by
  classical
  let S := H.filter (fun e => ¬ Core H r d e)
  have sub : S ⊆ H := Finset.filter_subset _ _
  have nodense : ∀ J ⊆ S, J.Nonempty → ¬ Dense J d := by
    intro J hj hn hd
    obtain ⟨e,he,hmax⟩ := Finset.exists_max_image J r hn
    exact (Finset.mem_filter.mp (hj he)).2 ⟨J,hj.trans sub,he,hmax,hd⟩
  have vsub : vertices S ⊆ vertices H := Finset.biUnion_subset_biUnion_of_subset_left _ sub
  have le := (peel nodense).trans (Nat.mul_le_mul_right d (Finset.card_le_card vsub))
  have eq : (cores H r d).card + S.card = H.card := Finset.card_filter_add_card_filter_not _
  omega

/-- Claim 4.3 with any integer threshold not exceeding a quarter of the average degree. -/
theorem core_half [Fintype V] (r : Sym2 V → ℕ) (hd : 2 * Fintype.card V * d ≤ H.card) :
    H.card ≤ 2 * (cores H r d).card := by
  have le := retained r d H
  have hv := Nat.mul_le_mul_right d (Finset.card_le_univ (vertices H))
  rw [mul_assoc] at hd
  omega

end EpicFail.Odd
