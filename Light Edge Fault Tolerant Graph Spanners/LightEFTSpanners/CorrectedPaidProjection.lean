import LightEFTSpanners.CorrectedPaidDescent

/-! Charge one connectivity query per projected key during pruning.
The output table copies each retained key to its two endpoints. -/
namespace LightEFTSpanners.Pack.Meter
open Finset Raw Raw.Binary
variable {n k m : ℕ}

def pruneRows (es : List (Key n)) : Finset (Key n) × ℕ :=
  es.foldr (fun e z =>
    let h := ask ends z.1 1 (ends e).1 (ends e).2
    (if h.1 then z.1 else insert e z.1,z.2+(4+h.2))) (∅,1)

def pruneFee (n m : ℕ) := 1+m*(4+querySlots n m 1)

theorem pruneRows_spec (es : List (Key n)) (hm : es.length ≤ m) :
    (pruneRows es).1 = prune (canSpan ends) es ∧
    (pruneRows es).2 ≤ 1+es.length*(4+querySlots n m 1) := by
  induction es with
  | nil => exact ⟨rfl,by simp [pruneRows]⟩
  | cons e es ih =>
    obtain ⟨ha,hb⟩ := ih (by simp only [List.length_cons] at hm; omega)
    have hs : (pruneRows es).1 ⊆ es.toFinset := fun f hf => by
      rw [ha] at hf
      exact List.mem_toFinset.mpr ((prune_spec (canSpan_spec ends) es).2.1 f hf)
    have hl := (card_le_card hs).trans (List.toFinset_card_le _)
    have ht := ask_bound ends (hl.trans (by simp only [List.length_cons] at hm; omega : es.length ≤ m))
      1 (ends e).1 (ends e).2
    constructor
    · change (if (ask ends (pruneRows es).1 1 (ends e).1 (ends e).2).1 then
        (pruneRows es).1 else insert e (pruneRows es).1) = _
      rw [ha,(ask_spec _ _ _ _ _).1]
      rfl
    · change (pruneRows es).2 + (4+(ask ends (pruneRows es).1 1 (ends e).1 (ends e).2).2) ≤ _
      rw [List.length_cons,Nat.succ_mul]
      omega

def oneForest (ks : List (Key n)) (A : Finset (CopyKey n)) (m k : ℕ) :=
  let z := pruneRows (project ks A)
  ((ks.filter fun e => decide (e ∈ z.1)).map ends,tablePass n m k + z.2)

def forestFee (n m k : ℕ) := tablePass n m k + pruneFee n m

theorem oneForest_spec {ks : List (Key n)} (A : Finset (CopyKey n)) (k : ℕ) (hm : ks.length ≤ m) :
    (oneForest ks A m k).1 = writeRows ks A ∧
      (oneForest ks A m k).2 ≤ forestFee n m k := by
  have hl : (project ks A).length ≤ m := (List.length_filter_le ..).trans hm
  obtain ⟨he,hb⟩ := pruneRows_spec _ hl
  refine ⟨by simp only [oneForest,he,writeRows,trimmed]; rfl,?_⟩
  exact Nat.add_le_add_left (hb.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) _)) _

def emit (ks : List (Key n)) (A : Colors (CopyKey n) k) (m : ℕ) :=
  let y := freeze (List.finRange k) (fun i => oneForest ks (A i) m k)
  (freeze (List.finRange k) (fun i => (read y i).1),
    tablePass n m k + ∑ i, (read y i).2)

def emitFee (n m k : ℕ) := tablePass n m k + k*forestFee n m k

theorem emit_spec {ks : List (Key n)} (A : Colors (CopyKey n) k) (hm : ks.length ≤ m) :
    read (emit ks A m).1 = render ks A ∧
    (emit ks A m).2 ≤ emitFee n m k := by
  have he (i) := oneForest_spec (A i) k hm
  have hb : ∑ i, (oneForest ks (A i) m k).2 ≤ ∑ _i : Fin k, forestFee n m k :=
    sum_le_sum fun i _ => (he i).2
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hb
  simp only [emit,render,read_freeze]
  exact ⟨funext fun i => (he i).1,Nat.add_le_add_left hb _⟩

end LightEFTSpanners.Pack.Meter
