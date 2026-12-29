import Final.Saturation
import Extension.Tables
open SimpleGraph Finset Amplification Extension
open scoped Classical
namespace Final
noncomputable section
variable {L : ℝ} {i j n s d : ℕ}
def cost (n s i j : ℕ) : ℝ :=
  (n : ℝ)^((i : ℝ)/11) * (s : ℝ)^((j : ℝ)/11)
lemma eleventh : cost n s i j ^ 11 = (n : ℝ)^i * (s : ℝ)^j := by
  unfold cost
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ n),
    ← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ s),
    show ((11 : ℕ) : ℝ) = 11 by norm_num,div_mul_cancel₀ _ (by norm_num),
    div_mul_cancel₀ _ (by norm_num),Real.rpow_natCast,Real.rpow_natCast]

lemma compare {w : ℝ} (hw : 0 ≤ w)
    (ineq : (n : ℝ)^i * (s : ℝ)^j ≤ w^11) : cost n s i j ≤ w := by
  by_contra! bad
  have lt := pow_lt_pow_left₀ bad hw (by decide : 11 ≠ 0)
  rw [eleventh] at lt
  exact lt.not_ge ineq

/-- Finite geometric obligation for the middle windows. -/
def Supply (n s i j : ℕ) (L : ℝ) : Prop :=
  ∃ (V I : Type) (_ : Fintype V) (_ : Fintype I) (G : SimpleGraph V)
    (S : Finset V) (f : I ↪ Sym2 V),
    Fintype.card V ≤ n ∧ S.card ≤ s ∧
    (∀ a, ∃ x ∈ S, ∃ y ∈ S, Nonempty (Exposure G x y (f a))) ∧
    (n : ℝ)^i * (s : ℝ)^j ≤ (L*Fintype.card I)^11

def Hard (n s : ℕ) (w L : ℝ) := Target true n s 0 w L
lemma weaken {a b : ℝ} (h : Hard n s a L) (le : b ≤ a) : Hard n s b L := by
  obtain ⟨G,P,hp,lower⟩ := h
  exact ⟨G,P,hp,fun H hs => le.trans (lower H hs)⟩
lemma from_supply (hl : 0 ≤ L) (hs : 2 ≤ s) (hsn : s ≤ n) (h : Supply n s i j L) :
    Hard n s (cost n s i j) L := by
  obtain ⟨V,I,hv,hi,G,S,f,hn,ht,c,le⟩ := h
  apply pad (P := S ×ˢ S) G hl (by simp [feasible,hs,hsn]) hn (by simpa [count,square])
  intro H hH
  exact (compare (by positivity) le).trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast certified G S f c H hH) hl)

lemma falls (hl : (4 : ℝ) ≤ L) (hs : 2 ≤ s) (hsn : s ≤ n) :
    Hard n s n L ∧ Hard n s ((s : ℝ)^2) L := by
  have space : feasible true n s := by simp [feasible,hs,hsn]
  obtain ⟨P,hp,lo⟩ := ends (hs.trans hsn) true s space 0
  constructor
  · apply pad (Threshold.line n) (by linarith : 0 ≤ L) space (Fintype.card_fin _).le hp
    intro H h
    exact le_trans (by exact_mod_cast lo H h : (n : ℝ) ≤ 2*H.edgeFinset.card)
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  obtain ⟨G,S,hS,hard⟩ := cliqueFamily n s hs hsn
  refine ⟨G,S ×ˢ S,⟨S,hS,rfl⟩,?_⟩
  intro H hH
  have lo' := hard H hH
  norm_num at lo'
  exact lo'.trans (mul_le_mul_of_nonneg_right hl (by positivity))

/-- Only two middle windows require new geometric graphs. -/
theorem windows (hd : 2 ≤ d) (hl : (4 : ℝ) ≤ L)
    (plane : ∀ n s : ℕ, d ≤ s → s ≤ n → n ≤ s^4 → s^2 ≤ n → Supply n s 10 4 L)
    (space : ∀ n s : ℕ, d ≤ s → s ≤ n → n ≤ s^2 → s^16 ≤ n^9 → Supply n s 9 6 L) :
    Family (10/11) (4/11) L d ∧ Family (9/11) (6/11) L d := by
  have both (n s : ℕ) (ds : d ≤ s) (sn : s ≤ n) :
      Hard n s (cost n s 10 4) L ∧ Hard n s (cost n s 9 6) L := by
    have hs := hd.trans ds
    obtain ⟨path,clique⟩ := falls hl hs sn
    rcases le_total (s^2) n with h|h
    · have mid : Hard n s (cost n s 10 4) L := by
        rcases le_total (s^4) n with low|high
        · apply weaken path (compare (by positivity) _)
          calc
            _ ≤ (n : ℝ)^10*n := mul_le_mul_of_nonneg_left (by exact_mod_cast low) (by positivity)
            _ = _ := by ring
        exact from_supply (by linarith) hs sn (plane n s ds sn high h)
      refine ⟨mid,weaken mid (compare (by unfold cost; positivity) ?_)⟩
      rw [eleventh]
      calc
        _ = (n : ℝ)^9*s^4*(s : ℝ)^2 := by ring
        _ ≤ (n : ℝ)^9*s^4*n := mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by positivity)
        _ = _ := by ring
    · have mid : Hard n s (cost n s 9 6) L := by
        rcases le_total (s^16) (n^9) with low|high
        · exact from_supply (by linarith) hs sn (space n s ds sn h low)
        apply weaken clique (compare (by positivity) _)
        calc
          _ ≤ (s : ℝ)^16*s^6 := mul_le_mul_of_nonneg_right (by exact_mod_cast high) (by positivity)
          _ = _ := by ring
      refine ⟨weaken mid (compare (by unfold cost; positivity) ?_),mid⟩
      rw [eleventh]
      calc
        _ = (n : ℝ)^9*s^4*n := by ring
        _ ≤ (n : ℝ)^9*s^4*(s : ℝ)^2 := mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by positivity)
        _ = _ := by ring
  constructor
  · intro n s ds sn
    obtain ⟨G,P,hp,lower⟩ := (both n s ds sn).1
    simp [shape] at hp
    obtain ⟨S,hS,rfl⟩ := hp
    exact ⟨G,S,hS,by simpa [cost] using lower⟩
  · intro n s ds sn
    obtain ⟨G,P,hp,lower⟩ := (both n s ds sn).2
    simp [shape] at hp
    obtain ⟨S,hS,rfl⟩ := hp
    exact ⟨G,S,hS,by simpa [cost] using lower⟩
end
end Final
