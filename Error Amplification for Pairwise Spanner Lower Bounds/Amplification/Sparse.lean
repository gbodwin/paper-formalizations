import Amplification.Statement
open SimpleGraph Finset
namespace Amplification
open scoped Classical
noncomputable section
namespace Matching
variable {N : ℕ}
abbrev W (N : ℕ) := Fin N × Fin 2
def graph (I : Finset (Fin N)) : SimpleGraph (W N) where
  Adj x y := x.1 = y.1 ∧ x.1 ∈ I ∧ x.2 ≠ y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.1 ▸ h.2.1,h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2 rfl⟩
def demands (I : Finset (Fin N)) : Finset (W N × W N) := I.image fun i => ((i,0),(i,1))
def key (i : Fin N) : Sym2 (W N) := s((i,0),(i,1))

lemma edges (I : Finset (Fin N)) : (graph I).edgeFinset.card ≤ I.card := by
  have sub : (graph I).edgeFinset ⊆ I.image key := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      have adj : (graph I).Adj x y := mem_edgeFinset.mp he
      obtain ⟨i,a⟩ := x
      obtain ⟨j,b⟩ := y
      obtain ⟨e,h,h'⟩ := adj
      change i = j at e
      subst j
      refine mem_image.mpr ⟨i,h,Sym2.eq_iff.mpr ?_⟩
      change a ≠ b at h'
      simp only [Prod.mk.injEq,true_and]
      omega
  exact (card_le_card sub).trans card_image_le

lemma forced (I : Finset (Fin N)) (H : SimpleGraph (W N)) {b : ℕ}
    (h : Spans (graph I) H (demands I) b) : I.card ≤ H.edgeFinset.card := by
  apply card_le_card_of_injOn key
  · intro i hi
    have e : (graph I).Adj (i,0) (i,1) := ⟨rfl,hi,by simp⟩
    have he := h.2 ((i,0),(i,1)) (mem_image_of_mem _ hi)
    change H.edist (i,0) (i,1) ≤ (graph I).edist (i,0) (i,1) + b at he
    rw [edist_eq_one_iff_adj.mpr e] at he
    have hw := edist_ne_top_iff_reachable.mp (ne_top_of_le_ne_top (by simp) he)
    obtain ⟨p⟩ := hw
    have step {u v : W N} (hne : u ≠ v) (w : H.Walk u v) : ∃ x, H.Adj u x := by
      cases w with
      | nil => contradiction
      | cons e _ => exact ⟨_,e⟩
    obtain ⟨⟨j,c⟩,hc⟩ := step (by simp) p
    obtain ⟨he,_,hne⟩ := h.1 hc
    change i = j at he
    change (0 : Fin 2) ≠ c at hne
    subst j
    have ec : c = 1 := by omega
    subst c
    exact mem_edgeFinset.mpr hc
  · intro i _ j _ eq
    rcases Sym2.eq_iff.mp eq with h|h <;> exact congrArg Prod.fst h.1

theorem sparse {n p t m k : ℕ} (ht : t ≤ 2*p) (hp : p ≤ t^2)
    (hn : t ≤ n) (hm : m ≤ t) (hk : 0 < k) : Output n p t m k := by
  let N := n*t^(k-1)
  have size : t^k ≤ (univ : Finset (Fin N)).card := by
    rw [card_univ,Fintype.card_fin,power hk t]
    exact Nat.mul_le_mul_right _ hn
  obtain ⟨U,_,hu⟩ := exists_subset_card_eq size
  obtain ⟨I,hi,hI⟩ := exists_subset_card_eq
    (show m*t^(k-1) ≤ U.card from (Nat.mul_le_mul_right _ hm).trans_eq ((power hk t).symm.trans hu.symm))
  have fac : 1 ≤ 10^k := Nat.one_le_pow _ _ (by decide)
  have fac' : 1 ≤ k+k*k := by omega
  refine finish (graph I) (demands I) (U ×ˢ univ) hk ht hp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    unfold N; omega
  · rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,mul_comm N]
    apply Nat.mul_le_mul_right
    exact le_trans (by decide : 2 ≤ 10)
      ((Nat.le_mul_of_pos_right _ fac').trans (Nat.le_mul_of_pos_right _ fac))
  · have hmp : m ≤ 2*p := hm.trans ht
    apply card_image_le.trans
    rw [hI]
    exact (Nat.mul_le_mul_right _ (hmp.trans (by omega : 2*p ≤ 4*p))).trans_eq (mul_assoc ..)
  · rw [card_product,hu,card_univ,Fintype.card_fin]; omega
  · rw [card_product,hu,card_univ,Fintype.card_fin,mul_comm (t^k)]
    exact Nat.mul_le_mul_right _ (by omega)
  · intro q hq
    obtain ⟨i,h,rfl⟩ := mem_image.mp hq
    exact mem_product.mpr ⟨mem_product.mpr ⟨hi h,mem_univ _⟩,mem_product.mpr ⟨hi h,mem_univ _⟩⟩
  · apply ((edges I).trans_eq hI).trans
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (by decide) fac') fac)
  · intro H h
    rw [← hI]
    exact (forced I H h).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))))
end Matching
end
end Amplification
