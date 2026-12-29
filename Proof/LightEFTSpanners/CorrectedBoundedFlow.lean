import LightEFTSpanners.CorrectedFlowCuts

/-! Decide a cut lower bound with exactly k rounds of integral flow.
The dependence is polynomial in numeric k. All uses for unweighted
connectivity will cap k by a graph-size bound. -/
namespace LightEFTSpanners.Flow
open Finset
variable {n : ℕ} (c : Capacity n) (s t : V n)

def advance (z : ℕ × Flux n) : ℕ × Flux n :=
  match find (residual c z.2) t s with
  | none => z
  | some xs => (z.1+1,push z.2 xs)

def run : ℕ → ℕ × Flux n := Nat.rec (0,zero n) (fun _ z => advance c s t z)

theorem run_succ (k : ℕ) : run c s t (k+1) = advance c s t (run c s t k) := rfl

def reaches (k : ℕ) : Bool := decide ((run c s t k).1 = k)

theorem run_spec (k : ℕ) :
    let z := run c s t k
    Feasible c s t z.1 z.2 ∧ z.1 ≤ k ∧
      (z.1 = k ∨ find (residual c z.2) t s = none) := by
  induction k with
  | zero => exact ⟨zero_feasible c s t,le_rfl,Or.inl rfl⟩
  | succ k ih =>
    obtain ⟨ha,hk,h⟩ := ih
    rw [run_succ,advance]
    cases he : find (residual c (run c s t k).2) t s with
    | none => exact ⟨ha,hk.trans (Nat.le_succ _),Or.inr he⟩
    | some xs =>
      obtain ⟨hr,hd,_⟩ := find_spec _ _ _ he
      have hfull := h.resolve_right (by simp [he])
      exact ⟨push_feasible ha hr hd,Nat.succ_le_succ hk,Or.inl (congrArg Nat.succ hfull)⟩

theorem reaches_iff (k : ℕ) : reaches c s t k = true ↔ Lower c s t k := by
  obtain ⟨ha,hk,h⟩ := run_spec c s t k
  rw [reaches,decide_eq_true_eq]
  constructor
  · intro he
    exact he ▸ lower_of_flow ha
  · intro hl
    rcases h with h | h
    · exact h
    · obtain ⟨hs,ht,hv⟩ := cut_of_stuck ha h
      exact Nat.le_antisymm hk ((hl _ hs ht).trans hv.le)

theorem cut_or_flow (k : ℕ) :
    let z := run c s t k
    let S := separator (residual c z.2) t
    (reaches c s t k = true ∧ Feasible c s t k z.2) ∨
    (reaches c s t k = false ∧ s ∈ S ∧ t ∉ S ∧ cutValue c S = z.1 ∧ z.1 < k) := by
  obtain ⟨ha,hk,h⟩ := run_spec c s t k
  by_cases he : (run c s t k).1 = k
  · left
    rw [he] at ha
    exact ⟨decide_eq_true he,ha⟩
  · obtain ⟨hs,ht,hv⟩ := cut_of_stuck ha (h.resolve_left he)
    exact Or.inr ⟨decide_eq_false he,hs,ht,hv,lt_of_le_of_ne hk he⟩

/-- A finite integral max-flow/min-cut threshold equivalence. -/
theorem lower_iff_feasible (k : ℕ) :
    Lower c s t k ↔ ∃ a, Feasible c s t k a := by
  refine ⟨fun hl => ?_,fun ⟨_,ha⟩ => lower_of_flow ha⟩
  have he := of_decide_eq_true ((reaches_iff c s t k).mpr hl)
  have ha := (run_spec c s t k).1
  rw [he] at ha
  exact ⟨_,ha⟩

end LightEFTSpanners.Flow
