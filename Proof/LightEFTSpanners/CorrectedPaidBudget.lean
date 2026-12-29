import LightEFTSpanners.CorrectedPaidPurchases

/-! Budget search with explicit trial charges. Even a failing
budget trial pays for all purchases and the final preserver test. -/
namespace LightEFTSpanners.SeedMatrix.Meter
open Finset Raw SeedBudget
variable {n m b q : ℕ} {xs : List (Row n)}

def trial (xs : List (Row n)) (q B : ℕ) : Bool × ℕ :=
  let out := attemptPaid xs q B
  (Flow.checkSubset xs out.1 q,16+out.2+allFlows n xs.length)

def trialSlots (n m b : ℕ) := 16+buySlots n m b m+allFlows n m

def passes (xs : List (Row n)) (q B : ℕ) :=
  Flow.checkSubset xs (attempt (xs.map Row.key) (query xs q) B) q

theorem trial_spec (hv : Valid xs) (hb : Encoded xs b) (hq : q+1 ≤ n)
    {B : ℕ} (h : B ≤ top xs) :
    (trial xs q B).1 = passes xs q B ∧ (trial xs q B).2 ≤ trialSlots n xs.length b := by
  obtain ⟨he,hc⟩ := attempt_spec hv hb hq h
  exact ⟨congrArg (fun F => Flow.checkSubset xs F q) he,
    Nat.add_le_add_right (Nat.add_le_add_left hc _) _⟩

def bisectPaid (xs : List (Row n)) (q : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ :=
  Nat.rec (fun _ hi => (hi,1)) (fun _ go lo hi =>
    let mid := midway lo hi
    let y := trial xs q mid
    let s := if y.1 then go lo mid else go (mid+1) hi
    (s.1,s.2+(16+y.2)))

def searchSlots (n m b r : ℕ) := 1+r*(16+trialSlots n m b)

theorem bisect_step_paid (xs : List (Row n)) (q r lo hi : ℕ) :
    bisectPaid xs q (r+1) lo hi =
    let mid := midway lo hi
    let s := if (trial xs q mid).1 then bisectPaid xs q r lo mid else bisectPaid xs q r (mid+1) hi
    (s.1,s.2+(16+(trial xs q mid).2)) := rfl

theorem search_spec (hv : Valid xs) (hb : Encoded xs b) (hq : q+1 ≤ n)
    (r lo hi : ℕ) (hl : lo ≤ top xs+1) (hh : hi ≤ top xs) :
    (bisectPaid xs q r lo hi).1 = bisect (passes xs q) r lo hi ∧
    (bisectPaid xs q r lo hi).1 ≤ top xs ∧
    (bisectPaid xs q r lo hi).2 ≤ searchSlots n xs.length b r := by
  induction r generalizing lo hi with
  | zero => exact ⟨rfl,hh,by simp [bisectPaid,searchSlots]⟩
  | succ r ih =>
    have hm : midway lo hi ≤ top xs := by unfold midway; omega
    obtain ⟨he,hc⟩ := trial_spec hv hb hq hm
    rw [bisect_step_paid,bisect_step,searchSlots,Nat.succ_mul,← add_assoc 1]
    dsimp only
    rw [he]
    split
    · obtain ⟨ha,ht,hs⟩ := ih lo _ hl hm
      exact ⟨ha,ht,Nat.add_le_add hs (Nat.add_le_add_left hc _)⟩
    · obtain ⟨ha,ht,hs⟩ := ih _ hi (Nat.succ_le_succ hm) hh
      exact ⟨ha,ht,Nat.add_le_add hs (Nat.add_le_add_left hc _)⟩

def records (n m : ℕ) := 64*(n+m+1)^3
def total (n m b : ℕ) :=
  records n m + searchSlots n m b (digitsBound m b) + buySlots n m b m

def generatePaid (xs : List (Row n)) (q : ℕ) : SeedData n × ℕ :=
  let z := bisectPaid xs q ((top xs).log2+1) 0 (top xs)
  let out := attemptPaid xs q z.1
  ((out.1,0),records n xs.length+z.2+out.2)

theorem budget_digits (hv : Valid xs) (hb : Encoded xs b) :
    (top xs).log2 + 1 ≤ digitsBound xs.length b := by
  by_cases h : top xs = 0
  · rw [h,Nat.log2_zero]; unfold digitsBound; omega
  · exact (Nat.log2_lt h).mpr (ceiling_digits hv hb)

theorem generate_spec (hv : Valid xs) (hb : Encoded xs b) (hq : q+1 ≤ n) :
    (generatePaid xs q).1 = compute xs q ∧
    (generatePaid xs q).2 ≤ total n xs.length b := by
  obtain ⟨he,ht,hc⟩ := search_spec hv hb hq ((top xs).log2+1) 0 (top xs) (Nat.zero_le _) le_rfl
  obtain ⟨ha,hs⟩ := attempt_spec hv hb hq ht
  have hh := budget_digits hv hb
  refine ⟨?_,Nat.add_le_add (Nat.add_le_add_left (hc.trans ?_) _) hs⟩
  · simp only [generatePaid,ha]
    rw [he]
    rfl
  · unfold searchSlots; gcongr

end LightEFTSpanners.SeedMatrix.Meter
