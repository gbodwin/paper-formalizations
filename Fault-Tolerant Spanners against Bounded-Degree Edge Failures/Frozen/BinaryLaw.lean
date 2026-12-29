prelude
import PrefixLaw
namespace PairLaw
open LocalGraph JointCover Rounding Lottery
variable {n N T d j i : Nat}

structure Binary where
  block : Nat → Nat
  valid : ∀ j, block j < 2^j
  lower : ∀ j, 2*block j ≤ block (j+1)
  upper : ∀ j, block (j+1) ≤ 2*block j + 1

def before (x y : Binary) := ∃ j, x.block j < y.block j
theorem stable {x y : Binary} (h : x.block j < y.block j) (he : j ≤ i) :
    x.block i < y.block i := by
  induction he with
  | refl => exact h
  | @step k h ih => have := x.upper k;have := y.lower k; change x.block (k+1) < y.block (k+1); omega

theorem excludes {x y : Binary} (h : x.block j < y.block j) : ¬ before y x := by
  rintro ⟨i,hi⟩
  rcases Nat.le_total i j with h' | h'
  · exact Nat.lt_asymm h (stable hi h')
  · exact Nat.lt_asymm hi (stable h h')

noncomputable def sampleAt (p : Binary) (x : E n → Binary) : State n :=
  fun e => @decide (before (x e) p) (Classical.propDecidable _)

def Guaranteed (p : Binary) (j T : Nat) (f : E n → Nat) :=
  ∀ x : E n → Binary, (∀ e, (x e).block j = f e) → UnitRouter (sampleAt p x) T

def boxes (n P j : Nat) := draw (P+1) (List.range (2^j)) (allPairs n)

theorem cylinder (p : Binary) (hn : n ≤ N) (hN : 2 ≤ N)
    (hp : 0 < p.block j) (hd : 36*2^j*Sharp.floorDeg Sharp.K N ≤ n*p.block j)
    (ht : n*(2^j)^T ≤ (n*p.block j)^T) (hf : n*n*N^5 ≤ 2^j) :
    safe (boxes n (p.block j) j) (Guaranteed p j T) (N^4) := by
  have h := outer hp (p.valid _) hn hN hd ht hf
  have eq := prefix_draw (p.valid j) (allPairs n) (fun _ => 1)
  simp only [mconst,Nat.mul_one] at eq
  rw [safe,boxes,eq]
  refine ⟨h.1,Nat.le_trans (Nat.mul_le_mul_right _ ?_) h.2⟩
  rw [Sample.count,Sample.count,← prefix_draw (p.valid j)]
  apply mono
  intro f _
  by_cases hs : Sure (p.block j) (2^j) T (fun e => cell (p.block j) (f e))
  · have hg : Guaranteed p j T f := by
      intro x hx
      apply (hs (sampleAt p x) ?_).2
      intro e he
      simp only [cell,decide_eq_false_iff_not,← hx e] at he
      simp only [← hx e]
      rcases Nat.lt_or_gt_of_ne he with hl | hl
      · have hb : before (x e) p := ⟨_,hl⟩
        simp [sampleAt,cell,hb,hl]
      · simp [sampleAt,cell,excludes hl,Nat.not_lt_of_ge (Nat.le_of_lt hl)]
    simp [hg]
  · simp [hs,Sample.bit];split <;> omega

theorem lemma_B_1_binary (p : Binary) (hn : n ≤ N) (hN : 2 ≤ N)
    (hd : 36*Sharp.floorDeg Sharp.K N ≤ d) (ht : n ≤ d^T)
    (hp : d*2^i ≤ n*p.block i)
    (hj : i ≤ j) (hf : n*n*N^5 ≤ 2^j) :
    safe (boxes n (p.block j) j) (Guaranteed p j T) (N^4) := by
  have he : d*2^j ≤ n*p.block j := by
    clear hf
    induction hj with
    | refl => exact hp
    | @step k h ih =>
      rw [Nat.pow_succ,← Nat.mul_assoc]
      apply Nat.le_trans (Nat.mul_le_mul_right 2 ih)
      rw [Nat.mul_assoc,Nat.mul_comm _ 2]
      exact Nat.mul_le_mul_left _ (p.lower _)
  have hd' : 0 < d := by
    have hh := Nat.le_trans (Nat.mul_le_mul_left 36 (Nat.le_max_left _ _)) hd
    unfold Sharp.floorDeg at hh;omega
  have hx := Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le (Nat.mul_pos hd'
    (Nat.pow_pos (by decide : 0 < 2))) he)
  apply cylinder p hn hN hx _ _ hf
  · rw [Nat.mul_right_comm]
    exact Nat.le_trans (Nat.mul_le_mul_right _ hd) he
  · apply Nat.le_trans (Nat.mul_le_mul_right _ ht)
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left he _
end PairLaw
