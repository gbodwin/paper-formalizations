import OnlineReachabilityPreservers.TangleCleaning
import OnlineReachabilityPreservers.RaffleObstruction

/-! A forest cover of the original discrepant walks continues to work
after removal of one residue of scales. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Tangle
open Finset Raffle
local notation "Before" => SourceAudit.BeforeIn
variable {n k : ℕ} {I T : Type*} [Fintype I] {rows : I → List (Fin n)}
  {F : T → List (Step I (Fin n))} {j : T → I} {x : T → Fin n}
  (d : I → ℕ) (s : Fin 32)

def Similar (i l : I) := 50*d i ≤ 51*d l ∧ 50*d l ≤ 51*d i

omit [Fintype I] in
theorem survive {i a b} (h : Before (strip d s rows) i a b) : gap (d i) ≠ s := by
  intro eq
  have on := h.1
  simp [strip,eq] at on

omit [Fintype I] in
theorem restore (ss : ∀ i, (rows i).Nodup)
    {a b es} (w : Walk (strip d s rows) b a es) :
    Walk rows b a es ∧ ∀ e ∈ es, gap (d e.1) ≠ s := by
  induction w with
  | nil => exact ⟨.nil _,by simp⟩
  | @cons x y z i es step w ih =>
    refine ⟨.cons (listBefore_of_sublist (ss i) (part d s rows i) step) ih.1,?_⟩
    intro e m
    rcases List.mem_cons.mp m with rfl|m
    · exact survive d s step
    exact ih.2 e m

theorem restrict (ss : ∀ i, (rows i).Nodup) (pos : ∀ i, 0 < d i)
    (plan : Cover rows k (Similar d) F j x) :
    Cover (strip d s rows) k (fun i l => top d s i = top d s l) F j x := by
  intro i a b es ab w simple len
  obtain ⟨path,live⟩ := restore d s ss w
  rcases plan (listBefore_of_sublist (ss i) (part d s rows i) ab) path simple len with safe | guard
  · left
    intro e m
    obtain ⟨l,r⟩ := safe e m
    unfold top
    rw [agree (pos i) (pos e.1) (survive d s ab) (live e m) l r]
  exact .inr guard

end OnlineReachabilityPreservers.Tangle
