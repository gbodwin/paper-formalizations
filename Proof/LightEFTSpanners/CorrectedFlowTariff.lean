import LightEFTSpanners.CorrectedPackingProducer

/-! Integer flow work space and a charged implementation. Every
residual search uses n sweeps over an n by n matrix. An update scans
at most n arcs per entry. A generated capacity counts at most two
orientations per active identity, even on loops. -/
namespace LightEFTSpanners.Pack.Meter
open Finset Flow
variable {n : ℕ} {E : Type*}

theorem route_size {g : Residual n} {t u : Fin n} {xs : Arcs n} {r : ℕ}
    (h : (search g t r)[u.val] = some xs) : xs.length ≤ n := by
  have hn := ((search_consistent g t r).2 u xs h).2.1
  simpa using hn.length_le_card

theorem delta_size (xs : Arcs n) (u v : Fin n) : (delta xs u v).natAbs ≤ xs.length := by
  induction xs with
  | nil => simp [delta]
  | cons e xs ih =>
    have hc : (changeAt u v e).natAbs ≤ 1 := by
      unfold changeAt
      split_ifs <;> decide
    change (changeAt u v e + delta xs u v).natAbs ≤ xs.length + 1
    omega

theorem multi_size (G : Net (Fin n) E) (D : Finset E) (u v : Fin n) :
    atCell (multi G D) u v ≤ 2*D.card := by
  rw [multi,at_cell]
  have h : 2*D.card = ∑ _e ∈ D, (2:ℕ) := by simp [mul_comm]
  rw [h]
  apply sum_le_sum
  intro e _
  unfold arc
  split_ifs <;> decide

theorem flow_size (G : Net (Fin n) E) (D : Finset E) (s t u v : Fin n) (r : ℕ) :
    (atCell (run (multi G D) s t r).2 u v).natAbs ≤ 2*D.card := by
  have h := (run_spec (multi G D) s t r).1
  have hs := h.skew u v
  have hu := h.cap u v
  have hv := h.cap v u
  have hm := multi_size G D u v
  have hm' := multi_size G D v u
  omega

/-- Charge one slot per scalar instruction with bounded operand
access. A transition checks a route-table entry, performs up to n
residual comparisons and copies a route of at most n arcs. The
matrix update counts up to n signed contributions per cell. -/
def searchSlots (n : ℕ) := 8 + 4*n + n*(4+n*(12+16*n))
def pushSlots (n : ℕ) := 4 + n*n*(8+16*n)
def stageSlots (n : ℕ) := 8 + searchSlots n + pushSlots n

def chargedRun (c : Capacity n) (s t : Fin n) : ℕ → (ℕ × Flux n) × ℕ :=
  Nat.rec ((0,zero n),4+n*n) (fun _ z =>
    let d := find (residual c z.1.2) t s
    let fee := z.2 + (8 + searchSlots n)
    match d with
    | none => (z.1,fee)
    | some xs => ((z.1.1+1,push z.1.2 xs),fee + pushSlots n))

theorem chargedRun_succ (c : Capacity n) (s t : Fin n) (r : ℕ) :
    chargedRun c s t (r+1) =
      let z := chargedRun c s t r
      let fee := z.2 + (8 + searchSlots n)
      match find (residual c z.1.2) t s with
      | none => (z.1,fee)
      | some xs => ((z.1.1+1,push z.1.2 xs),fee + pushSlots n) := rfl

theorem chargedRun_spec (c : Capacity n) (s t : Fin n) (r : ℕ) :
    (chargedRun c s t r).1 = run c s t r ∧
    (chargedRun c s t r).2 ≤ 4+n*n + r*stageSlots n := by
  induction r with
  | zero => exact ⟨rfl,by simp [chargedRun]⟩
  | succ r ih =>
    rw [run_succ,advance,Nat.succ_mul]
    rw [chargedRun_succ]
    dsimp only
    rw [ih.1]
    unfold stageSlots at *
    cases h : find (residual c (run c s t r).2) t s <;> simp only <;> refine ⟨trivial,?_⟩ <;> omega

def networkSlots (n m : ℕ) := 12 + n*n*(16+32*m)
def querySlots (n m r : ℕ) := networkSlots n m + (4+n*n + r*stageSlots n)

def ask (G : Net (Fin n) E) (D : Finset E) (r : ℕ) (s t : Fin n) :=
  let z := chargedRun (multi G D) s t r
  (decide (z.1.1 = r),networkSlots n D.card + z.2)

theorem ask_spec (G : Net (Fin n) E) (D : Finset E) (r : ℕ) (s t : Fin n) :
    (ask G D r s t).1 = joined G D r s t ∧
    (ask G D r s t).2 ≤ querySlots n D.card r := by
  obtain ⟨ha,hb⟩ := chargedRun_spec (multi G D) s t r
  exact ⟨by simp only [ask,ha,joined,reaches],Nat.add_le_add_left hb _⟩

end LightEFTSpanners.Pack.Meter
