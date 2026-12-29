import AppendixGrid
namespace BH.Source
open Finset MeasureTheory
open Classical

theorem unit_ranks {m : ℕ} (w : Space m ℝ) (I : Finset Label) (n : ℕ) :
    Regular (shifted m 1 w) (m+1) n 0 I := by
  intro a _ b _ lt
  left
  apply (meet_hits (shifted m 1) (m+1) a b w).trans
  have h : (1:ℝ) ≤ slope 1 b.1 - slope 1 a.1 := by
    simp only [slope,Nat.cast_one,div_one,le_sub_iff_add_le]
    exact_mod_cast (show 1 + a.1 ≤ b.1 by omega)
  exact lemma4_far (draws m clip) _ _ h (fun i v => diff (shifted m 1 v) a b i)
    (m+1) (fun i v => diff_next _ a b i) w

theorem thin (L M C q b n p : ℕ) (hn : 3 ≤ n) (hp : 1 ≤ p) (hq : 1 ≤ q) (hl : 2 ≤ L)
    (fit : 4*L*C ≤ M) (enough : p ≤ b*(M/2)) (ranks : b ≤ C*q+1-q)
    (scale : q=1 ∨ 16*q*Real.log n ≤ (L:ℝ))
    (len : L*M ≤ n) (count : b*(M/2) ≤ n^2) :
    GridFamily n p L b false := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show L ≠ 0 by omega)
  obtain ⟨D,sub,sz⟩ := exists_subset_card_eq (s:=ranks4 q C) (n:=b) (by
    rw [ranks4,Nat.card_Icc];exact ranks)
  let I := D ×ˢ seeds4 M
  have size : I.card = b*(M/2) := by
    rw [show I = D ×ˢ seeds4 M from rfl,card_product,sz,seeds4,card_image_iff.mpr]
    · rw [Nat.card_Icc,Nat.add_sub_cancel]
    intro i _ j _ e
    exact Nat.cast_injective (R:=ℝ) (congrArg Prod.snd e)
  have start (a) (ha : a ∈ I) : Start4 M C q a := by
    obtain ⟨h,g⟩ := mem_product.mp ha
    exact start4 M C q hq _ (mem_product.mpr ⟨sub h,g⟩)
  have rank : (I.image Prod.fst).card ≤ b := by
    rw [← sz]
    apply card_le_card
    intro x hx
    obtain ⟨a,h,rfl⟩ := mem_image.mp hx
    exact (mem_product.mp h).1
  obtain ⟨w,h,reg,ld⟩ := graph4 M C m q n hq hn fit I (size.le.trans count) start
  have bas : Basis (grid4 M C (offsets w)) m (shifted m q w) I b := by
    have rig (a) (ha : a ∈ I) := rigid4 (h a ha)
    rcases scale with rfl|scale
    · have ord := ordered_shifts m 1 w
      have r := unit_ranks w I n
      exact make_basis (by omega) (by simp;positivity) ord r (loads_of_small ord _ _ _ _ r) rig rank
    rw [Nat.cast_succ] at scale
    exact make_basis (by omega) scale (ordered_shifts _ _ _) reg ld rig rank
  obtain ⟨S,dom,card⟩ := domain4 M C (offsets w)
  simpa only [zero_add,one_mul] using expand_grid bas (by omega) (nn4 _ _ _ _) dom false
    (by simp) 0 n p (Or.inl rfl) hp (enough.trans size.ge) (by simpa only [zero_add,one_mul,card])

end BH.Source
