import Ledger.Copies
import PolynomialVFT.Cap
noncomputable section
namespace PolynomialVFT.Ledger
open SimpleGraph Finset VFTSpanners
attribute [local instance] Classical.propDecidable
variable {n t f C m : ℕ}

def pairs (a : ℕ) : SimpleGraph (Fin a × Bool) where
  Adj x y := x.1 = y.1 ∧ x.2 ≠ y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

theorem pairs_rigid (a t : ℕ) : rigid (pairs a) t := by
  intro x y ha p _hl
  cases p with
  | nil => exact (ha.ne rfl).elim
  | cons h p =>
    rename_i z
    have he : z = y := by
      exact Prod.ext (h.1.symm.trans ha.1) ((by decide : ∀ a b c : Bool, a ≠ b → a ≠ c → b = c) _ _ _ h.2 ha.2)
    simp [he]

theorem pairs_count (a : ℕ) : a ≤ (pairs a).edgeFinset.card := by
  let F : Fin a → (pairs a).edgeFinset := fun i =>
    ⟨s((i,true),(i,false)),mem_edgeFinset.mpr ((mem_edgeSet _).mpr
      (show (pairs a).Adj (i,true) (i,false) from ⟨rfl,by simp⟩))⟩
  have hin : Function.Injective F := by
    intro i j he
    have hh : s((i,true),(i,false)) = s((j,true),(j,false)) := congrArg Subtype.val he
    simpa [Sym2.eq_iff] using hh
  simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective F hin

theorem linear (hm : m ≤ C*(min f n*n)) (hn : n < 2 → m = 0) :
    competitive n t f m (12*C) := by
  by_cases h : n < 2
  · exact ⟨⊥,by simp [hn h],fun _ _ => bot_le⟩
  let r := min (n/2) (f/2+1)
  let a := n/(2*r)
  have hr : 1 ≤ r := by unfold r;omega
  have hrf : 2*(r-1) ≤ f := by unfold r;omega
  have he : min f n ≤ 3*r := by unfold r;omega
  have ha : 1 ≤ a := (Nat.le_div_iff_mul_le (by omega : 0 < 2*r)).mpr (by unfold r;omega)
  have hn' : n ≤ 4*r*a := by
    have hh : n < 2*r*(a+1) := Nat.lt_mul_div_succ _ (by omega)
    nlinarith only [hh,Nat.mul_le_mul_left (2*r) (by omega : a+1 ≤ 2*a)]
  apply witness (force_copies hrf (pairs_rigid a t))
  · rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_bool]
    rw [mul_assoc,mul_comm]
    exact Nat.mul_div_le _ _
  · refine hm.trans ((Nat.mul_le_mul_left C (Nat.mul_le_mul he hn')).trans ?_)
    refine le_trans ?_ (Nat.mul_le_mul_left _
      ((Nat.mul_le_mul_right _ (pairs_count a)).trans (count_copies _ r)))
    exact le_of_eq (by ring)

variable {V : Type} [DecidableEq V] [Fintype V] {G H : SimpleGraph V} {w : Sym2 V → ℝ}

omit [DecidableEq V] in
theorem sparse (h : ¬ Dense G f) : competitive (Fintype.card V) t f G.edgeFinset.card 12 := by
  apply linear (C:=1)
  · rw [one_mul]
    by_cases hf : f ≤ Fintype.card V
    · rw [min_eq_left hf]
      exact le_of_not_ge fun hh => h ⟨hf,hh⟩
    · rw [min_eq_right (le_of_not_ge hf),← pow_two]
      exact edges G
  · intro hn
    have := G.card_edgeFinset_le_card_choose_two.trans_eq (Nat.choose_eq_zero_of_lt hn)
    omega

theorem capped {k : ℕ} (hf : 1 ≤ f) (hn : f ≤ Fintype.card V) (hk : depth V ≤ k)
    (h : Result G H w (cap V k) f C) :
    competitive (Fintype.card V) (2*k-1) f H.edgeFinset.card (12*(2*C)) := by
  rw [cap,min_eq_right hk] at h
  apply linear
  · rw [min_eq_left hn]
    have hd : 1 ≤ depth V := by unfold depth;omega
    exact (units hd h (depth_scale hf)).trans_eq (by ring)
  · intro hn'
    have := H.card_edgeFinset_le_card_choose_two.trans_eq (Nat.choose_eq_zero_of_lt hn')
    omega
end PolynomialVFT.Ledger
