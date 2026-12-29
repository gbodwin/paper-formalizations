import ReachabilityPreservers.TreeDual

namespace ReachabilityPreservers.Cert
open Finset Rounding MDGC
variable {V : Type*} [LinearOrder V] [Fintype V] {G Q P H : Graph V} {h b : ℕ}

structure Submission (V : Type*) where
  flows : Tables V
  prices : Graph V → Dual V
  trees : Solutions V
  splits : Graph V → V → Prices V

def checkAt (G Q : Graph V) (h : ℕ) (s : Submission V) : Bool :=
  flowAccept G Q (Density.depth (Fintype.card V)) (s.flows Q) (s.prices Q) &&
    decide (∀ r : V, treeAccept (pattern G r h) (s.trees Q r) Q (s.splits Q r) = true)

def Accepted (G P : Graph V) (h : ℕ) (s : Submission V) :=
  ∀ Q ⊆ Density.active G P, Q.Nonempty → checkAt G Q h s = true

/-- A finite whole-family audit. It can require exponentially many residuals. -/
def residuals (G P : Graph V) := (Density.active G P).powerset.erase ∅

def audit (G P : Graph V) (h : ℕ) (s : Submission V) : Bool :=
  decide (∀ Q ∈ residuals G P, checkAt G Q h s = true)

theorem residual_count (G P : Graph V) :
    (residuals G P).card = 2^(Density.active G P).card-1 := by
  rw [residuals,card_erase_of_mem (mem_powerset.mpr (empty_subset _)),card_powerset]

variable {s : Submission V}

theorem audit_iff : audit G P h s = true ↔ Accepted G P h s := by
  simp only [audit,decide_eq_true_eq,residuals,mem_erase,mem_powerset,Accepted,nonempty_iff_ne_empty]
  exact ⟨fun f _ m n => f _ ⟨n,m⟩,fun f _ m => f _ m.2 m.1⟩

theorem services (e : Accepted G P h s) :
    Optimizer G P s.flows ∧ Solver G P h s.trees := by
  constructor
  · intro Q sub ne
    have z := e Q sub ne
    rw [checkAt,Bool.and_eq_true] at z
    exact flow_sound z.1
  intro Q sub ne r
  have z := e Q sub ne
  rw [checkAt,Bool.and_eq_true,decide_eq_true_eq] at z
  exact tree_sound (z.2 r)

variable [Nonempty V]

/-- All service hypotheses have been reduced to exact Boolean checks.
No assertion about finding passing certificates is needed for soundness. -/
theorem certified (hn : 2 ≤ Fintype.card V) (hb : 0 < b) (c : ℕ)
    (e : Accepted G P (3*b) s) (opt : SteinerOptimal G P H) :
    let n := Fintype.card V
    let Z := Joint.law G P c (smallLaw G P s.flows (family s.trees (3*b)) c)
    0 < Z.card ∧ (∀ A ∈ Z, Preserves G A P) ∧
    n^c * (Z.filter fun A =>
      coefficient b (Joint.excess (MDGC.constant (3*b) c b (overhead (3*b))) b c) *
        n^(4*b+7) * H.card^(7*b) < A.card^(7*b)).card ≤ Z.card :=
  MDGC.approximation hn hb c (services e).2 (services e).1 opt
end ReachabilityPreservers.Cert
