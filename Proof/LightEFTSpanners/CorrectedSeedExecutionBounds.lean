import LightEFTSpanners.CorrectedSeedMachine

/-! Link the solver register bounds to the intermediate purchase
states actually passed to the full-scan queries. -/
namespace LightEFTSpanners.SeedMatrix.Meter
open Raw Raw.Binary SeedBudget StrictLP

variable {n q b B r : ℕ} {xs : List (Row n)}

theorem intermediate (hv : Valid xs) (hb : Encoded xs b) (hq : q+1 ≤ n)
    (hB : B ≤ top xs) (hr : r ≤ xs.length) :
    (buy xs q ((xs.length+1)*B) r).1 ⊆ keys xs ∧ (xs.length+1)*B+r ≤ maxT xs := by
  have ht : (xs.length+1)*B+r ≤ maxT xs := Nat.add_le_add (Nat.mul_le_mul_left _ hB) hr
  rw [(buy_spec hv hb hq _ _ ht).1]
  exact ⟨(loop_budget (es:=xs.map Row.key) (query_spec xs q) _ _).1,ht⟩

theorem actually_safe (hv : Valid xs) (hq : q+1 ≤ n) (hB : B ≤ top xs)
    (hr : r < xs.length) (e : Key n) :
    let F := (buy xs q ((xs.length+1)*B) r).1
    let T := (xs.length+1)*B+r
    let R := limit (Fintype.card (Col n)) (exponent (Col n) (boundA xs q T) (denom xs))
    StrictLP.Meter.Safe (heightBits n xs.length (rowBits xs)) R
      (system none (denom xs) (forms xs q F e T)) := by
  have hb := rows_fit (xs:=xs) le_rfl
  obtain ⟨hs,ht⟩ := intermediate hv hb hq hB hr.le
  exact safe_all hv hb hq _ hs e _ ht

theorem loaded (hv : Valid xs) (hq : q+1 ≤ n) (hB : B ≤ top xs) (hr : r < xs.length)
    (e : Key n) :
    let F := (buy xs q ((xs.length+1)*B) r).1
    let T := (xs.length+1)*B+r
    let z := ask xs q F e T
    z.1 = query xs q F e T ∧ z.2 ≤ probeSlots n xs.length (rowBits xs) := by
  have hb := rows_fit (xs:=xs) le_rfl
  obtain ⟨_,ht⟩ := intermediate hv hb hq hB hr.le
  exact ⟨ask_eq _ _ _ _ _,ask_slots hv hb hq ht⟩

end LightEFTSpanners.SeedMatrix.Meter
