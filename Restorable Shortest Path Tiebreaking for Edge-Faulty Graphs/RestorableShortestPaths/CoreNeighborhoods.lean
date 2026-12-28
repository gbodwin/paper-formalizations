import RestorableShortestPaths.CoreCenterRate

/-!
# Simultaneous center count and neighborhood coverage

Every high-degree vertex sees more than f sampled neighbors. The sample
size bound uses the exponential moment from CoreCenterRate, independently
of the extra logarithmic slack used for neighborhood coverage.
-/

namespace RestorableShortestPaths.Distributed.Additive

open Truncated Sample Cluster

variable {n b c f r d : Nat} {G : Graph (Fin n)} {C : Finset (Fin n)}

def Neighborhoods (G : Graph (Fin n)) (f d k : Nat) (C : Finset (Fin n)) : Prop :=
  ∀ x, (f+1)*(d*k) ≤ (neighbors G x).card → f+1 ≤ (neighbors G x ∩ C).card

def SuitableCenters (G : Graph (Fin n)) (f b c : Nat) (C : Finset (Fin n)) : Prop :=
  C.card ≤ quota n b c ∧ Neighborhoods G f (rate n b) (coverLog n c) C

theorem cover_probability (hn : 2 ≤ n) (hf : f ≤ 3) (c : Nat) :
    (n+n*(f+1))*n^(c+3) ≤ 2^coverLog n c := by
  have h₁ : f+2 ≤ n^3 := by
    exact (show f+2 ≤ 2^3 by omega).trans (Nat.pow_le_pow_left hn _)
  have h₂ : n+n*(f+1) ≤ n^4 := by
    calc
      _ = n*(f+2) := by ring
      _ ≤ n*n^3 := Nat.mul_le_mul_left _ h₁
      _ = _ := by ring
  apply (Nat.mul_le_mul_right _ h₂).trans
  rw [← Nat.pow_add,show 4+(c+3) = c+3+4 by omega,coverLog,blocks,
    Nat.mul_comm (c+3+4),Nat.pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_log2_self.le _

theorem neighborhoods_often (G : Graph (Fin n)) (hn : 2 ≤ n) (hf : f ≤ 3)
    (hd : 2 ≤ d) (c : Nat) :
    Usually n (c+3) (fun a : Mask n d => Neighborhoods G f d (coverLog n c) (centers a)) := by
  classical
  let bad := Finset.univ.filter (fun a : Mask n d =>
    ¬ Enough G f d (coverLog n c) n (centers a))
  apply Usually.of_exception bad
  · rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    have hm := Nat.le_mul_of_pos_right n (show 0 < d by omega)
    have hb : bad.card*2^coverLog n c ≤ (n+n*(f+1))*d^n := sample_tail G hd hm _ _
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n+n*(f+1) by omega)
    rw [Nat.mul_left_comm]
    exact (Nat.mul_le_mul_left _ (cover_probability hn hf c)).trans hb
  · intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun he => ha he.2⟩

theorem centers_often (G : Graph (Fin n)) (hn : 2 ≤ n) (hf : f ≤ 3)
    (b c : Nat) :
    Usually n (c+2) (fun a : Coin n b => SuitableCenters G f b c (centers a)) :=
  Usually.inter hn (few_centers hn b c)
    (neighborhoods_often G hn hf (rate_bound hn b).1 c)

theorem SuitableCenters.enough (h : SuitableCenters G f b c C) :
    Enough G f (rate n b) (coverLog n c) (quota n b c) C :=
  ⟨h.1.trans (Nat.le_mul_of_pos_right _ (coverLog_pos _ _)),h.2⟩

end RestorableShortestPaths.Distributed.Additive
