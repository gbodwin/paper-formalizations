import VFTEmulators.Seven
import VFTEmulators.Five

namespace VFTEmulators
open Finset
open scoped ENNReal
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {s f : ℕ}
local notation "N" => Fintype.card V

def cap7 (n f s : ℕ) := 3*n*f + n*s*(2+12*Nat.clog 2 (n+1))

theorem seven_size (G : Graph V) (W : Sym2 V → ℝ≥0∞) (hf : f ≤ N) (hs : 0 < s)
    (w : Tape (V × V) (block N f s) (rounds N f)) :
    (sevenOutput G W s f w).card ≤ cap7 N f s := by
  have a : (weighted G W (s+f+f) w).card ≤ N*(s+f+f) + block N f s * rounds N f := by
    apply (card_union_le ..).trans
    apply Nat.add_le_add
    · unfold scaffold
      apply card_biUnion_le.trans
      rw [← card_univ]
      apply sum_le_card_nsmul
      intro x _
      exact card_image_le.trans
        ((cheapest (nbr G x) (undirected W x) (s+f+f)).choose_spec.2.1.le.trans (min_le_left ..))
    · exact card_image_le.trans ((card_filter_le _ _).trans (by simp))
  have b : (univ.biUnion fun x =>
      (centers G W s f x).image fun y => s(x,y)).card ≤ N*(s+f) := by
    apply card_biUnion_le.trans
    rw [← card_univ]
    apply sum_le_card_nsmul
    intro x _
    exact card_image_le.trans (plan G W s f x).size
  apply (card_union_le ..).trans
  apply (Nat.add_le_add a b).trans
  have h := budget5 hf hs
  unfold cap7
  unfold rate5 at h
  nlinarith only [h]

theorem has_fourth (n f : ℕ) : ∃ s : ℕ, n*f*(f+1) ≤ s^4 :=
  ⟨_,Nat.le_self_pow (by decide) _⟩

def fourth (n f : ℕ) := Nat.find (has_fourth n f)

theorem fourth_exact (n f : ℕ) :
    n*f*(f+1) ≤ (fourth n f)^4 ∧ ∀ s < fourth n f, s^4 < n*f*(f+1) :=
  ⟨Nat.find_spec (has_fourth n f),fun _ h => lt_of_not_ge (Nat.find_min (has_fourth n f) h)⟩

abbrev SevenSpace (V : Type*) [Fintype V] (f : ℕ) :=
  Tape (V × V) (block (Fintype.card V) f (fourth (Fintype.card V) f))
    (rounds (Fintype.card V) f)

theorem randomized_seven (G : Graph V) (W : Sym2 V → ℝ≥0∞) (hf : 0 < f) (hfn : f ≤ N) :
    ∃ B : Finset (SevenSpace V f),
      (N+1)^(3*f) * B.card ≤ Fintype.card (SevenSpace V f) ∧
      (∀ w : SevenSpace V f, (sevenOutput G W (fourth N f) f w).card ≤ cap7 N f (fourth N f)) ∧
      (∀ w ∉ B, Emulator G (sevenOutput G W (fourth N f) f w) (undirected W) f 7) ∧
      ∃ w, w ∉ B := by
  have hn := lt_of_lt_of_le hf hfn
  let : Nonempty V := Fintype.card_pos_iff.mp hn
  let s := fourth N f
  let S := sevenBoxes G W s f
  have hs : N*f*(f+1) ≤ s^4 := (fourth_exact N f).1
  have hp : 0 < s := by
    by_contra! h
    rw [show s = 0 by omega] at hs
    exact (not_le_of_gt (Nat.mul_pos (Nat.mul_pos hn hf) (Nat.succ_pos f))) (by simpa using hs)
  have hb : 0 < block N f s := Nat.succ_pos _
  exact ⟨bad (block N f s) (rounds N f) S, failure_bound S hb hf (index_card V f),
    seven_size G W hfn hp, seven_good G W hf hs, exists_good S hb hf hn (index_card V f)⟩

theorem theorem_1_1_k4 (G : Graph V) (W : Sym2 V → ℝ≥0∞) (hf : 0 < f) (hfn : f ≤ N) :
    ∃ H : Graph V, Emulator G H (undirected W) f 7 ∧
      H.card ≤ 3*N*f + N*fourth N f*(2+12*Nat.clog 2 (N+1)) := by
  obtain ⟨_,_,size,good,w,hw⟩ := randomized_seven G W hf hfn
  exact ⟨_,good w hw,size w⟩

end
end VFTEmulators
