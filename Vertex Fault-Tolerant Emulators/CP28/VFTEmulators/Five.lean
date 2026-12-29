import VFTEmulators.Lightest

namespace VFTEmulators
open Finset
open scoped ENNReal
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {f s n : ℕ}
local notation "N" => Fintype.card V

def rate5 (n f s : ℕ) := n*f + n*s*(1+12*Nat.clog 2 (n+1))

theorem budget5 (hf : f ≤ n) (hs : 0 < s) :
    n*(s+f) + block n f s * rounds n f ≤ rate5 n f s := by
  have h : block n f s * f ≤ n*s+n*s := by
    unfold block
    rw [add_mul,one_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) (hf.trans (Nat.le_mul_of_pos_right _ hs))
  unfold rounds rate5
  calc
    _ = n*(s+f) + block n f s*f*(6*Nat.clog 2 (n+1)) := by ring
    _ ≤ n*(s+f) + (n*s+n*s)*(6*Nat.clog 2 (n+1)) := by gcongr
    _ = _ := by ring

theorem weighted_size (G : Graph V) (W : Sym2 V → ℝ≥0∞) (hf : f ≤ N) (hs : 0 < s)
    (w : Tape (V × V) (block N f s) (rounds N f)) :
    (weighted G W (s+f) w).card ≤ rate5 N f s := by
  apply le_trans _ (budget5 hf hs)
  apply (card_union_le ..).trans
  apply Nat.add_le_add
  · unfold scaffold
    apply card_biUnion_le.trans
    have h := sum_le_card_nsmul (univ : Finset V)
      (fun x => ((low G W (s+f) x).image fun y => s(x,y)).card) (s+f) (fun x _ =>
      card_image_le.trans ((cheapest (nbr G x) (undirected W x) (s+f)).choose_spec.2.1.le.trans
        (min_le_left ..)))
    rw [card_univ] at h
    exact h
  · unfold sampled
    exact card_image_le.trans ((card_filter_le _ _).trans (by simp))

def five (G : Graph V) (W : Sym2 V → ℝ≥0∞) (f : ℕ) (w : Space V f true) :=
  weighted G W (scale N f true + f) w

theorem randomized_five (G : Graph V) (W : Sym2 V → ℝ≥0∞) (hf : 0 < f) (hfn : f ≤ N) :
    ∃ B : Finset (Space V f true),
      (N+1)^(3*f) * B.card ≤ Fintype.card (Space V f true) ∧
      (∀ w, (five G W f w).card ≤ rate5 N f (scale N f true)) ∧
      (∀ w ∉ B, Emulator G (five G W f w) (undirected W) f 5) ∧
      ∃ w, w ∉ B := by
  have hn := lt_of_lt_of_le hf hfn
  let : Nonempty V := Fintype.card_pos_iff.mp hn
  let s := scale N f true
  let S := boxes (f := f) G W (s+f)
  have hs : N*f ≤ s^3 := (scale_exact N f true).1
  have hp : 0 < s := by
    by_contra! h
    rw [show s = 0 by omega] at hs
    exact (not_le_of_gt (Nat.mul_pos hn hf)) (by simpa using hs)
  have hb : 0 < block N f s := Nat.succ_pos _
  exact ⟨bad (block N f s) (rounds N f) S, failure_bound S hb hf (index_card V f),
    weighted_size G W hfn hp, weighted_good G W hf hs, exists_good S hb hf hn (index_card V f)⟩

/-- Theorem 2.1 via a lightest-neighbor construction. No path count premise. -/
theorem theorem_2_1 (G : Graph V) (W : Sym2 V → ℝ≥0∞) (hf : 0 < f) (hfn : f ≤ N) :
    ∃ H : Graph V, Emulator G H (undirected W) f 5 ∧
      H.card ≤ N*f + N*scale N f true*(1+12*Nat.clog 2 (N+1)) := by
  obtain ⟨_,_,size,good,w,hw⟩ := randomized_five G W hf hfn
  exact ⟨_,good w hw,size w⟩

end
end VFTEmulators
