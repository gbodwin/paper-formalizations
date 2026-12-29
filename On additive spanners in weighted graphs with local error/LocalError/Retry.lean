import LocalError.Conditioning

namespace LocalError.Bernoulli
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {t : ℕ}

def pool (V : Type) [Fintype V] [DecidableEq V] (B : Finset (Fin t)) :=
  accepts V B (Fintype.card V * B.card / t)

theorem retry (V : Type) [Fintype V] [DecidableEq V] (B : Finset (Fin t))
    (ht : 0 < t) (hn : 0 < Fintype.card V) :
    t^Fintype.card V ≤ t*(Fintype.card V*B.card/t+1)*(pool V B).card := by
  let n := Fintype.card V
  let k := n*B.card/t
  let D := (univ : Finset (V → Fin t)).filter (fun f => ¬(roots B f).card ≤ k)
  have hs : D.card * (k+1) ≤ ∑ f : V → Fin t, (roots B f).card := by
    have h := sum_le_sum (s := D) (fun f hf => Nat.succ_le_of_lt (not_le.mp (mem_filter.mp hf).2))
    simpa using h.trans (sum_le_sum_of_subset (subset_univ _))
  have he : (pool V B).card + D.card = t^n := by
    unfold pool accepts D k n
    rw [card_filter_add_card_filter_not,card_univ,Fintype.card_fun,Fintype.card_fin]
  have h1 : t*(k+1)*D.card ≤ n*B.card*t^n := by
    rw [show t*(k+1)*D.card = D.card*(k+1)*t by ring]
    exact (Nat.mul_le_mul_right t hs).trans (mean B hn).le
  have h2 : n*B.card + 1 ≤ t*(k+1) := Nat.lt_mul_div_succ _ ht
  have h3 := Nat.mul_le_mul_right (t^n) h2
  rw [add_mul,one_mul,← he,mul_add (t*(k+1)),he] at h3
  change t^n ≤ t*(k+1)*(pool V B).card
  omega

theorem live (V : Type) [Fintype V] [DecidableEq V] (B : Finset (Fin t))
    (ht : 0 < t) (hn : 0 < Fintype.card V) : (pool V B).Nonempty :=
  card_pos.mp (Nat.pos_of_mul_pos_left ((Nat.pow_pos ht).trans_le (retry V B ht hn)))

theorem rootBudget {B : Finset (Fin t)} {f : V → Fin t} (h : f ∈ pool V B) :
    (roots B f).card ≤ Fintype.card V*B.card/t := (mem_filter.mp h).2

theorem clippedSingle {B : Finset (Fin t)} {k : ℕ} (hb : B.card = min k t)
    (A : Finset V) (ht : 0 < t) (hn : 0 < Fintype.card V) (ha : t ≤ A.card*k) :
    (pool V B).card ≤ 5*(hits (pool V B) B A).card := by
  apply meanSingle B A ht hn
  rw [hb]
  rcases le_total k t with h|h
  · rwa [min_eq_left h]
  · rw [min_eq_right h]
    exact Nat.le_mul_of_pos_left _ (Nat.pos_of_mul_pos_right (ht.trans_le ha))

theorem clippedBoth {B : Finset (Fin t)} {k : ℕ} (hb : B.card = min k t)
    (A C : Finset V) (ht : 0 < t) (hn : 0 < Fintype.card V)
    (ha : t ≤ 2*(A.card*k)) (hc : t ≤ 2*(C.card*k))
    (hcap : 2*t ≤ Fintype.card V*k) :
    (pool V B).card ≤ 81*(hits (hits (pool V B) B A) B C).card := by
  rcases le_total k t with h|h
  · apply meanBoth B A C ht hn
    all_goals rwa [hb,min_eq_left h]
  have hB : B = univ := eq_univ_of_card B (by rw [hb,min_eq_right h,Fintype.card_fin])
  have all (Q : Finset V) (hq : t ≤ 2*(Q.card*k)) (S : Finset (V → Fin t)) :
      hits S B Q = S := by
    have hp := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_left (ht.trans_le hq))
    obtain ⟨v,hv⟩ := card_pos.mp hp
    exact filter_true_of_mem (fun f _ => not_disjoint_iff.mpr
      ⟨v,hv,root_mem.mpr (by rw [hB]; exact mem_univ _)⟩)
  rw [all A ha,all C hc]
  omega
end LocalError.Bernoulli
