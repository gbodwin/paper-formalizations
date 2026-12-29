import MLWAS.Graph
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
namespace MLWAS
open Finset
noncomputable section
open scoped Classical


/-- The theorem is parametric in the additive distance test, also allowing
    nonintegral weights. Only monotonicity and full-graph feasibility matter. -/
structure Problem (E : Type) where
  edges : Finset E
  test : ℕ → Finset E → Prop
  full : ∀ i, test i edges
  relax : ∀ {i j A B}, i ≤ j → A ⊆ B → test i A → test j B

variable {E : Type} {L : ℕ} {P : Problem E} {f R : ℕ → Finset E}

def Valid (P : Problem E) (i : ℕ) (H : Finset E) := H ⊆ P.edges ∧ P.test i H

def Feasible (P : Problem E) (L : ℕ) (R : ℕ → Finset E) :=
  (∀ i < L, Valid P i (R i)) ∧ (∀ i j, i ≤ j → j < L → R j ⊆ R i)

def cost (L : ℕ) (R : ℕ → Finset E) := ∑ i ∈ range L, (R i).card

def Exact (P : Problem E) (f : ℕ → Finset E) :=
  ∀ i, Valid P i (f i) ∧ ∀ H, Valid P i H → (f i).card ≤ H.card

theorem exact_exists (P : Problem E) : ∃ f, Exact P f := by
  have h : ∀ i, ∃ F, Valid P i F ∧ ∀ H, Valid P i H → F.card ≤ H.card := by
    intro i
    let A := P.edges.powerset.filter (P.test i)
    have ha : P.edges ∈ A := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,P.full _⟩
    obtain ⟨F,hF,m⟩ := exists_min_image A Finset.card ⟨_,ha⟩
    simp only [A,mem_filter,mem_powerset] at hF m
    exact ⟨F,hF,m⟩
  exact ⟨fun i => (h i).choose,fun i => (h i).choose_spec⟩

def propagate (jobs : Finset ℕ) (rate : ℕ → ℕ) (pieces : ℕ → Finset E) (i : ℕ) :=
  (jobs.filter (fun k => i < rate k)).biUnion pieces

theorem propagate_cost (L : ℕ) (jobs : Finset ℕ) (rate : ℕ → ℕ) (pieces : ℕ → Finset E) :
    cost L (propagate jobs rate pieces) ≤ ∑ k ∈ jobs, rate k * (pieces k).card := by
  unfold cost propagate
  apply le_trans (sum_le_sum (fun _ _ => card_biUnion_le))
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun k _ => ?_
  rw [← sum_filter]
  have h : (range L).filter (fun i => i < rate k) ⊆ range (rate k) :=
    fun _ hi => mem_range.mpr (mem_filter.mp hi).2
  simpa using Nat.mul_le_mul_right (pieces k).card (card_le_card h)

theorem propagate_valid (jobs : Finset ℕ) (rate first : ℕ → ℕ)
    (ok : ∀ i < L, Valid P i (f i)) (inside : ∀ k ∈ jobs, first k < L)
    (cover : ∀ i < L, ∃ k ∈ jobs, first k ≤ i ∧ i < rate k) :
    Feasible P L (propagate jobs rate (f ∘ first)) := by
  constructor
  · intro i hi
    constructor
    · intro e he
      obtain ⟨k,hk,h⟩ := mem_biUnion.mp he
      exact (ok _ (inside k (mem_filter.mp hk).1)).1 h
    · obtain ⟨k,hk,lo,up⟩ := cover i hi
      apply P.relax lo _ (ok _ (inside k hk)).2
      intro e he
      exact mem_biUnion.mpr ⟨k,mem_filter.mpr ⟨hk,up⟩,he⟩
  · intro i j ij _ e he
    obtain ⟨k,hk,h⟩ := mem_biUnion.mp he
    obtain ⟨mem,lt⟩ := mem_filter.mp hk
    exact mem_biUnion.mpr ⟨k,mem_filter.mpr ⟨mem,lt_of_le_of_lt ij lt⟩,h⟩

def each (L : ℕ) (f : ℕ → Finset E) :=
  propagate (range L) Nat.succ f

theorem each_spec (ok : ∀ i < L, Valid P i (f i)) :
    Feasible P L (each L f) ∧ cost L (each L f) ≤ ∑ i ∈ range L, (i+1)*(f i).card := by
  refine ⟨?_,propagate_cost ..⟩
  exact propagate_valid (range L) Nat.succ id ok (fun _ h => mem_range.mp h)
    (fun i hi => ⟨i,mem_range.mpr hi,le_rfl,Nat.lt_succ_self _⟩)

/-- Original levels are indexed by priority minus one. Job k has rate 2^k. -/
def first : ℕ → ℕ
  | 0 => 0
  | k+1 => 2^k

def depth (L : ℕ) := if L ≤ 1 then L else Nat.log 2 (L-1)+2
def rounding (L : ℕ) (f : ℕ → Finset E) :=
  propagate (range (depth L)) (fun k => 2^k) (f ∘ first)

theorem inside_round {k : ℕ} (hk : k < depth L) : first k < L := by
  unfold depth at hk
  split at hk
  · have : k = 0 := by omega
    simp [this,first]; omega
  · cases k with
    | zero => simp [first]; omega
    | succ k =>
      have h := Nat.pow_le_pow_right (show 0 < 2 by decide) (show k ≤ Nat.log 2 (L-1) by omega)
      have q := Nat.pow_log_le_self 2 (show L-1 ≠ 0 by omega)
      rw [first]
      omega

theorem cover_round {i : ℕ} (hi : i < L) :
    ∃ k ∈ range (depth L), first k ≤ i ∧ i < 2^k := by
  by_cases e : i = 0
  · subst i
    exact ⟨0,mem_range.mpr (by unfold depth; split <;> omega),le_rfl,by simp⟩
  have h := Nat.log_mono_right (b := 2) (show i ≤ L-1 by omega)
  exact ⟨Nat.log 2 i+1,mem_range.mpr (by unfold depth; split <;> omega),
    Nat.pow_log_le_self 2 e, Nat.lt_pow_succ_log_self (by decide) i⟩

theorem round_valid (ok : ∀ i < L, Valid P i (f i)) :
    Feasible P L (rounding L f) :=
  propagate_valid _ _ _ ok (fun _ hk => inside_round (mem_range.mp hk)) fun _ hi => cover_round hi

/-- The job at 2^(m+2) charges the preceding block [2^m,2^(m+1)). -/
theorem dyadic (ex : Exact P f) (feas : Feasible P L R) (m : ℕ) (hm : 2^m < L) :
    ∑ k ∈ range (m+2), 2^k * (f (first k)).card ≤ 4 * cost (2^m) R := by
  have charge : ∀ i j, i ≤ j → j < L → (f j).card ≤ (R i).card := by
    intro i j h hj
    exact ((ex _).2 _ (feas.1 _ hj)).trans (card_le_card (feas.2 i j h hj))
  induction m with
  | zero =>
    simp only [pow_zero] at hm
    have a := charge 0 0 le_rfl (by omega)
    have b := charge 0 1 (by decide) hm
    norm_num [sum_range_succ,first,cost]
    omega
  | succ m ih =>
    have he : 2^(m+1) = 2^m+2^m := by rw [pow_succ]; omega
    have low := ih (by omega)
    have block : 2^m * (f (2^(m+1))).card ≤
        ∑ i ∈ range (2^m), (R (2^m+i)).card := by
      simpa using sum_le_sum (s := range (2^m)) (f := fun _ => (f (2^(m+1))).card)
        (g := fun i => (R (2^m+i)).card)
        fun i hi => charge _ _ (by have := mem_range.mp hi; omega) hm
    rw [show m.succ+2 = (m+2)+1 by omega,sum_range_succ,first]
    unfold cost at low ⊢
    rw [show 2^m.succ = 2^m+2^m from he,sum_range_add _ (2^m) (2^m)]
    rw [he] at block
    rw [show 2^(m+2) = 4*2^m by ring, mul_assoc]
    omega

theorem theorem_four (ex : Exact P f) (feas : Feasible P L R) :
    Feasible P L (rounding L f) ∧ cost L (rounding L f) ≤ 4 * cost L R := by
  refine ⟨round_valid fun i _ => (ex i).1,(propagate_cost ..).trans ?_⟩
  simp only [Function.comp_apply,depth]
  split
  next h =>
    rcases (show L = 0 ∨ L = 1 by omega) with rfl|rfl
    · simp [cost]
    · simpa [cost,first] using ((ex 0).2 _ (feas.1 0 (by decide))).trans
        (show (R 0).card ≤ 4*(R 0).card by omega)
  next h =>
    have lt : 2^Nat.log 2 (L-1) < L := by
      have := Nat.pow_log_le_self 2 (show L-1 ≠ 0 by omega)
      omega
    exact (dyadic ex feas _ lt).trans (Nat.mul_le_mul_left _
      (sum_le_sum_of_subset_of_nonneg (range_mono lt.le) (fun _ _ _ => Nat.zero_le _)))

end
end MLWAS
