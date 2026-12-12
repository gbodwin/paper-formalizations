import LightEFTSpanners.CorrectedPaidExchange

/-! Run the instrumented exchanges. A step reserves the whole table
scan for a free edge even if it finds one at the first position.
The result agrees with the unpriced procedure after each iteration. -/
namespace LightEFTSpanners.Pack.Meter
open Finset
variable {n k : ℕ} {E : Type*} [DecidableEq E]
  {G : Net (Fin n) E} {D : Finset E} {p : Paint E k} {es : List E}

def tablePass (n m k : ℕ) := (m+k+2)*tableSlots n m k
def roundSlots (n m k : ℕ) := tablePass n m k + exchangeSlots n m k
def paintSlots (n m k : ℕ) := tableSlots n m k + (limit m k + 1)*roundSlots n m k

def advance (G : Net (Fin n) E) (D : Finset E) (es : List E) (p : Paint E k) :=
  let fee := tablePass n es.length k
  match es.find? (available D p) with
  | none => (p,fee)
  | some e =>
    if p.level e < D.card+1 then
      let z := exchange G es p e
      (z.1,fee+z.2)
    else (p,fee)

def iterate (G : Net (Fin n) E) (D : Finset E) (es : List E) (k : ℕ) : ℕ → Paint E k × ℕ :=
  Nat.rec (start E k,tableSlots n es.length k) (fun _ z =>
    let y := advance G D es z.1
    (y.1,z.2+y.2))

def color (G : Net (Fin n) E) (D : Finset E) (es : List E) (k : ℕ) :=
  iterate G D es k (limit D.card k + 1)

theorem advance_spec (h : Sound G D p) (hm : D.card ≤ es.length) :
    (advance G D es p).1 = step D es (canSpan G) p ∧
    (advance G D es p).2 ≤ roundSlots n es.length k := by
  unfold advance step roundSlots
  dsimp only
  cases he : es.find? (available D p) with
  | none => exact ⟨rfl,Nat.le_add_right _ _⟩
  | some e =>
    obtain ⟨ha,hb⟩ := exchange_spec h hm e
    dsimp only
    split
    · exact ⟨ha,Nat.add_le_add_left hb _⟩
    · exact ⟨rfl,Nat.le_add_right _ _⟩

theorem size_of_cover (hes : ∀ e ∈ D, e ∈ es) : D.card ≤ es.length :=
  (card_le_card (show D ⊆ es.toFinset from
    fun e he => List.mem_toFinset.mpr (hes e he))).trans (List.toFinset_card_le _)

theorem iterate_spec (G : Net (Fin n) E) (hes : ∀ e ∈ D, e ∈ es) (k r : ℕ) :
    (iterate G D es k r).1 = steps D es (canSpan G) k r ∧
    (iterate G D es k r).2 ≤ tableSlots n es.length k + r*roundSlots n es.length k := by
  induction r with
  | zero => exact ⟨rfl,by simp [iterate]⟩
  | succ r ih =>
    have hp := (steps_spec (canSpan_spec G) hes k r).1
    have ha : Sound G D (iterate G D es k r).1 := ih.1.symm ▸ hp
    obtain ⟨h1,h2⟩ := advance_spec ha (size_of_cover hes)
    rw [ih.1] at h1
    constructor
    · exact (show (advance G D es (iterate G D es k r).1).1 = _ from by rw [ih.1,h1]; rfl)
    · change (iterate G D es k r).2 + (advance G D es (iterate G D es k r).1).2 ≤ _
      rw [Nat.succ_mul,← Nat.add_assoc]
      exact Nat.add_le_add ih.2 h2

theorem color_spec (G : Net (Fin n) E) (hes : ∀ e ∈ D, e ∈ es) (k : ℕ) :
    (color G D es k).1 = paint D es (canSpan G) k ∧
      (color G D es k).2 ≤ paintSlots n es.length k := by
  obtain ⟨he,hb⟩ := iterate_spec G hes k (limit D.card k + 1)
  refine ⟨he,hb.trans ?_⟩
  have hh := size_of_cover hes
  unfold paintSlots limit
  gcongr

end LightEFTSpanners.Pack.Meter
