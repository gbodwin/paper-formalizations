import Encoding
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Cost
open Learn Algorithmic Algorithmic.Quad
variable {V : Type} [Fintype V] [Nonempty V]
def Rewards (a : (V → ℝ) → V → ℝ) (k : ℕ) :=
  ∀ z, Prob z → ∀ i, ∃ r : ℕ, r ≤ k ∧ a z i = r

theorem scores {a : (V → ℝ) → V → ℝ} {k : ℕ} (ha : Rewards a k)
    (t : ℕ) (i : V) : ∃ r : ℕ, r ≤ t*k ∧ run a t i = r := by
  induction t with
  | zero => exact ⟨0,by simp,by simp [run_zero]⟩
  | succ t ih =>
    obtain ⟨s,hs,es⟩ := ih
    obtain ⟨r,hr,er⟩ := ha _ (play_prob (run_nn a t)) i
    let c := ⌈ev (play (run a t)) (a (play (run a t)))⌉₊
    refine ⟨s+r-c, by rw [Nat.succ_mul]; omega,?_⟩
    rw [run_step,update,es,er,← add_sub_assoc]
    change max 0 ((s:ℝ)+r-c) = _
    rcases le_total c (s+r) with g|g
    · rw [Nat.cast_sub g,Nat.cast_add,max_eq_right]
      exact sub_nonneg.mpr (by exact_mod_cast g)
    · rw [Nat.sub_eq_zero_of_le g,Nat.cast_zero,max_eq_left]
      exact sub_nonpos.mpr (by exact_mod_cast g)

def playSize (n t k : ℕ) := t*k+n*(t*k+1)+n

theorem plays {a : (V → ℝ) → V → ℝ} {k : ℕ} (ha : Rewards a k)
    (t : ℕ) (i : V) : Bits (playSize (Fintype.card V) t k) (play (run a t) i) := by
  have h (v) : Bits (t*k) (run a t v) := by
    obtain ⟨r,g,e⟩ := scores ha t v
    rw [e]; exact Bits.nat g
  unfold play playSize
  split
  · exact ((h i).div (Bits.sum h)).mono (by omega)
  · exact ((Bits.one (b := 0)).div (Bits.nat (le_refl (Fintype.card V)))).mono (by omega)

omit [Nonempty V] in
theorem inner (M : Mat V) (P : ℝ) (j : ℕ) : Rewards (pay M P j) (bound V j) := by
  intro p _ i
  rw [pay]
  cases e : check M P j p with
  | none => exact ⟨0,Nat.zero_le _,by simp⟩
  | some x =>
    have h := (failure e).2.1
    have u : Quad.dist x i ≤ 1 := (single_le_sum (f := Quad.dist x) (fun k _ => h.1 k) (mem_univ i)).trans_eq h.2
    refine ⟨⌊(bound V j:ℝ)*Quad.dist x i⌋₊,?_,rfl⟩
    have b := (Nat.floor_le (mul_nonneg (Nat.cast_nonneg (bound V j)) (h.1 i))).trans
      (mul_le_of_le_one_right (Nat.cast_nonneg _) u)
    exact_mod_cast b

variable (A : Mat V) (τ : ℝ) (Q : Mat V → Cut V) (κ : ℕ)
theorem outer (r : ℕ) : Rewards (reward A τ Q (certificate Q κ) r) (Fintype.card V) := by
  intro z hz i
  let M := had A (trial A τ Q z r).F
  let w := certificate Q κ M
  have hw : Prob w := choose_prob _ _ _
  let c := ⌊w i / weights z i⌋₊
  refine ⟨c,?_,rfl⟩
  have le := (le_div_iff₀ (weights_pos hz i)).mp
    (Nat.floor_le (div_nonneg (hw.1 i) (weights_pos hz i).le))
  have on : w i ≤ 1 := (single_le_sum (f := w) (fun k _ => hw.1 k) (mem_univ i)).trans_eq hw.2
  have g : (c:ℝ)*unif V i ≤ 1 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hz.1 i)) (Nat.cast_nonneg c)).trans (le.trans on)
  rw [unif,mul_one_div,div_le_iff₀ (by positivity),one_mul] at g
  exact_mod_cast g

def weightSize (n t : ℕ) := playSize n t n + n + 1
def listSize (b r : ℕ) := r * (b+4+1)
def residualSize (n b r t : ℕ) :=
  b + (weightSize n t + weightSize n t + listSize b r) + 1

variable {A τ} {b : ℕ}
theorem entries (ht : Bits b τ) {z : V → ℝ} (hz : Prob z) (r : ℕ) (p : V × V) :
    Bits (listSize b r) ((trial A τ Q z r).F p) := by
  refine (Bits.sum (b := b+4) (I := Fin r) (f := fun i =>
    if inside ((trial A τ Q z r).mask i) p then (trial A τ Q z r).coef i else 0) ?_).mono ?_
  rotate_left
  · simp [listSize]
  intro i
  split
  · change Bits _ (Oracle.coeff A (weights z) τ Q i.val)
    rw [(trial_step A τ Q hz i.val).2]
    split
    · exact Bits.zero
    · have h4 : Bits 4 4 := by simpa using Bits.nat (le_refl 4)
      split
      · exact ht.div h4
      · exact ht.neg.div h4
  · exact Bits.zero

theorem weighted (r t : ℕ) (i : V) :
    Bits (weightSize (Fintype.card V) t) (weights (state A τ Q (certificate Q κ) r t) i) := by
  have hu : Bits (Fintype.card V) (unif V i) :=
    ((Bits.one (b := 0)).div (Bits.nat (le_refl (Fintype.card V)))).mono (by omega)
  exact (plays (outer A τ Q κ r) t i).add hu

theorem residual (ha : ∀ p, Bits b (A p)) (ht : Bits b τ) (r t k : ℕ) (p : V × V) :
    let z := state A τ Q (certificate Q κ) r t
    Bits (residualSize (Fintype.card V) b k t) ((trial A τ Q z k).R A p) := by
  exact (ha p).sub (((weighted (A := A) (τ := τ) Q κ r t p.1).mul
    (weighted Q κ r t p.2)).mul (entries Q ht (state_prob A τ Q (certificate Q κ) r t) k p))

theorem calls (ha : ∀ p, Bits b (A p)) (ht : Bits b τ) (r t : ℕ) :
    let z := state A τ Q (certificate Q κ) r t
    ∀ M ∈ Arithmetic.calls A τ Q z r, ∀ p, Bits (residualSize (Fintype.card V) b r t) (M p) := by
  intro z M h p
  rcases List.mem_append.mp h with h|h
  · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
    have le := Nat.mul_le_mul_right (b+4+1) (Nat.le_of_lt_succ (List.mem_range.mp hk))
    exact (residual Q κ ha ht r t k p).mono (by unfold residualSize listSize; omega)
  · split at h
    · contradiction
    · obtain rfl := List.mem_singleton.mp h
      exact ((ha p).mul (entries (A := A) Q ht (state_prob A τ Q (certificate Q κ) r t) r p)).mono
        (by unfold residualSize; omega)

end GraphRegularity.Cost
