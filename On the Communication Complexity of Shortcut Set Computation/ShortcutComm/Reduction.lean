import ShortcutComm.Packet

/-! The exact deterministic transformation for each fixing of the public
randomness in Theorem 25. No agreement is assumed on failed executions. -/

namespace ShortcutComm
open Protocol
noncomputable section

abbrev Decision (I : Type) := Protocol (VectorBits I) (VectorBits I) (VectorBits I → Bool)

def Decision.correct {I : Type} (p : Decision I) (x y : VectorBits I) : Prop :=
  (p.out x y) y = true ↔ Disj x y

abbrev Task (V : Type) := LocalProtocol (Graph V) (Graph V) (Graph V)

def Success {V : Type} (p : Task V) (D : ℕ) (A B : Graph V) :=
  let H := answers p A B
  H.1 = H.2 ∧ Valid (A ⊔ B) H.1 D

namespace Paths
variable {V : Type} [DecidableEq V] {P : Family V} {D : ℕ}

def reduceDisj (P : Family V) (D : ℕ) (p : Task V) : Decision (Index P) :=
  (p.localize (privateGraph P) (privateGraph P)).bind fun H =>
    (sendBits (budget P D) (fun x => pack P D (H.1 (privateGraph P x)) x)).map fun m y =>
      bob P D (H.2 (privateGraph P y)) y m

theorem reduce_cost (P : Family V) (D : ℕ) (p : Task V) (x y : Bits P) :
    (reduceDisj P D p).cost x y =
      p.cost (privateGraph P x) (privateGraph P y) + P.card * D := by
  simp [reduceDisj,budget]
  exact cost_sendBits (P.card*D) _ x y

theorem reduce_correct (h : System P) (p : Task V) (x y : Bits P)
    (hs : Success p D (privateGraph P x) (privateGraph P y)) :
    Decision.correct (reduceDisj P D p) x y := by
  obtain ⟨he,hv⟩ := hs
  simp only [Decision.correct,reduceDisj,out_bind,out_map,out_localize,out_sendBits]
  simp only [answers] at he
  rw [← he]
  exact bob_spec h x y hv

theorem reduce_dag (h : System P) (x y : Bits P) :
    DAG (privateGraph P x ⊔ privateGraph P y) := h.dag.mono (subgraph _ _ _)

end Paths
end
end ShortcutComm
