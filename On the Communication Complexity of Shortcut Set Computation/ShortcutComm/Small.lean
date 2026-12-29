import ShortcutComm.Graph
import ShortcutComm.Protocol

/-! Appendix B.1.1. Exchange two complete Boolean matrices for small D.
For larger D the integer retuning pays for at most three hops per edge
and the two endpoint stars. -/

namespace ShortcutComm

namespace Small

open Protocol
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

open Classical in
def matrix (G : Graph V) : V × V → Bool := fun e => decide (G e.1 e.2)

def decode (bits : V × V → Bool) : Graph V := fun x y => bits (x,y) = true

omit [Fintype V] [DecidableEq V] in
@[simp] theorem decode_matrix (G : Graph V) : decode (matrix G) = G := by
  funext x y
  simp [decode, matrix]

def report (G : Graph V) : Graph V := fun x y => x ≠ y ∧ Reach G x y

omit [Fintype V] [DecidableEq V] in
theorem report_valid (G : Graph V) {D : ℕ} (hD : 1 ≤ D) : Valid G (report G) D := by
  refine ⟨fun _ _ h => h.2, ?_⟩
  intro x y h
  by_cases e : x = y
  · subst y
    exact ⟨0, Nat.zero_le _, .nil _⟩
  · exact ⟨1, hD, .single (Or.inr ⟨e, h⟩)⟩

def protocol (V : Type) [Fintype V] [DecidableEq V] :
    Protocol (Graph V) (Graph V) (Graph V) :=
  (exchange matrix matrix).map fun p => report (decode p.1 ⊔ decode p.2)

@[simp] theorem out_protocol (A B : Graph V) :
    (protocol V).out A B = report (A ⊔ B) := by simp [protocol]

theorem cost_protocol (A B : Graph V) :
    (protocol V).cost A B = 2 * (Fintype.card V * Fintype.card V) := by
  simp only [protocol, cost_map, cost_exchange, width, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_prod]
  rw [Nat.clog_pow 2 _ (by decide : 1 < 2)]

theorem small_spec {n D : ℕ} (hD : 1 ≤ D) (hd : D < 100) (A B : Input n) :
    Valid (A ⊔ B) ((protocol (Fin n)).out A B) D ∧
    (protocol (Fin n)).cost A B * D^2 ≤ 20000 * n^2 ∧
    edgeCount ((protocol (Fin n)).out A B) * D^3 ≤ 1000000 * n^2 := by
  rw [out_protocol, cost_protocol, Fintype.card_fin]
  refine ⟨report_valid _ hD, ?_, ?_⟩
  · have h : D^2 ≤ 100^2 := Nat.pow_le_pow_left (by omega) 2
    apply le_trans (Nat.mul_le_mul_left _ h)
    rw [Nat.mul_right_comm, Nat.pow_two n]
    exact Nat.le_refl _
  · have h : D^3 ≤ 100^3 := Nat.pow_le_pow_left (by omega) 3
    have he := edgeCount_le (report (A ⊔ B))
    rw [Fintype.card_fin] at he
    apply le_trans (Nat.mul_le_mul he h)
    rw [Nat.mul_comm, Nat.pow_two n]
    exact Nat.le_refl _

end
end Small

def retune (D : ℕ) := (D-2)/3

theorem retune_spec {D n : ℕ} (hd : 100 ≤ D) (hn : D^3 ≤ n) :
    8 ≤ retune D ∧ 3 * retune D + 2 ≤ D ∧ D ≤ 4 * retune D ∧ (retune D)^3 ≤ n := by
  unfold retune
  have le : (D-2)/3 ≤ D := by omega
  exact ⟨by omega, by omega, by omega, le_trans (Nat.pow_le_pow_left le 3) hn⟩

end ShortcutComm
