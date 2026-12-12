import LightEFTSpanners.CorrectedPaidProbe

/-! A full scan per purchase. The measured version may also
evaluate the queries after the first success. It selects exactly
the same first unpurchased affordable key. -/
namespace LightEFTSpanners.SeedMatrix.Meter
open Finset Raw SeedBudget
variable {n m b q T : ℕ} {xs : List (Row n)} {F : Finset (Key n)}

def inspect (xs : List (Row n)) (q : ℕ) (F : Finset (Key n)) (T : ℕ)
    (ks : List (Key n)) : Option (Key n) × ℕ :=
  ks.foldr (fun e a =>
    let y := ask xs q F e T
    (if decide (e ∉ F) && y.1 then some e else a.1,a.2 + (8+y.2))) (none,1)

def inspectSlots (n m b l : ℕ) := 1+l*(8+probeSlots n m b)

theorem inspect_spec (hv : Valid xs) (hb : Encoded xs b) (hq : q+1 ≤ n)
    (ht : T ≤ maxT xs) (ks : List (Key n)) :
    (inspect xs q F T ks).1 = pick ks (query xs q) F T ∧
      (inspect xs q F T ks).2 ≤ inspectSlots n xs.length b ks.length := by
  induction ks with
  | nil => exact ⟨rfl,by simp [inspect,inspectSlots]⟩
  | cons e es ih =>
    constructor
    · change (if decide (e ∉ F) && (ask xs q F e T).1 then some e
        else (inspect xs q F T es).1) = _
      rw [ask_eq,ih.1]
      simp only [pick,List.find?_cons]
      cases (decide (e ∉ F) && query xs q F e T) <;> rfl
    · change (inspect xs q F T es).2 + (8+(ask xs q F e T).2) ≤ _
      rw [inspectSlots,List.length_cons,Nat.succ_mul,← add_assoc 1]
      exact Nat.add_le_add ih.2 (Nat.add_le_add_left (ask_slots (F:=F) (e:=e) hv hb hq ht) _)

def buy (xs : List (Row n)) (q B : ℕ) : ℕ → Finset (Key n) × ℕ :=
  Nat.rec (∅,1) (fun r s =>
    let a := inspect xs q s.1 (B+r) (xs.map Row.key)
    (match a.1 with
      | none => s.1
      | some e => insert e s.1,s.2 + (16 + a.2)))

def buySlots (n m b r : ℕ) := 1+r*(16+inspectSlots n m b m)

theorem buy_spec (hv : Valid xs) (hb : Encoded xs b) (hq : q+1 ≤ n)
    (B r : ℕ) (ht : B+r ≤ maxT xs) :
    (buy xs q B r).1 = SeedBudget.loop (xs.map Row.key) (query xs q) B r ∧
    (buy xs q B r).2 ≤ buySlots n xs.length b r := by
  induction r with
  | zero => exact ⟨rfl,by simp [buy,buySlots]⟩
  | succ r ih =>
    obtain ⟨he,hc⟩ := ih (by omega)
    obtain ⟨ha,hs⟩ := inspect_spec (F:=(buy xs q B r).1) (T:=B+r) hv hb hq
      (by omega) (xs.map Row.key)
    constructor
    · rw [SeedBudget.loop_succ,SeedBudget.round,← he,← ha]
      change (match (inspect xs q (buy xs q B r).1 (B+r) (xs.map Row.key)).1 with
        | none => (buy xs q B r).1
        | some e => insert e (buy xs q B r).1) = _
      cases (inspect xs q (buy xs q B r).1 (B+r) (xs.map Row.key)).1 <;> rfl
    · change (buy xs q B r).2 + (16 + (inspect xs q (buy xs q B r).1 (B+r)
        (xs.map Row.key)).2) ≤ _
      rw [List.length_map] at hs
      rw [buySlots,Nat.succ_mul,← add_assoc 1]
      exact Nat.add_le_add hc (Nat.add_le_add_left hs _)

def attemptPaid (xs : List (Row n)) (q B : ℕ) :=
  buy xs q ((xs.length+1)*B) xs.length

theorem attempt_spec (hv : Valid xs) (hb : Encoded xs b) (hq : q+1 ≤ n)
    {B : ℕ} (h : B ≤ top xs) :
    (attemptPaid xs q B).1 = attempt (xs.map Row.key) (query xs q) B ∧
    (attemptPaid xs q B).2 ≤ buySlots n xs.length b xs.length := by
  rw [attempt,List.length_map]
  exact buy_spec hv hb hq _ _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _)

end LightEFTSpanners.SeedMatrix.Meter
