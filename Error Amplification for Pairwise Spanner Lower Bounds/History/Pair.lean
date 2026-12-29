import Extension.Pad
open SimpleGraph Finset Amplification Amplification.Product
open scoped Classical
namespace History
noncomputable section
variable {m u k : ℕ}

open Extension

/-- The inputs used from the Coppersmith–Elkin unweighted boundary-frame
construction. L measures box width in units of the radius, F the frame
scale and D the direction count. The constant c is independent of scale. -/
def Frame (L F D c : ℕ) : Prop :=
  ∃ (Y : Type) (_inst : Fintype Y) (G : SimpleGraph Y) (P : Finset (Y × Y)),
    Fintype.card Y ≤ L*F ∧ F ≤ (terminals P).card ∧ (terminals P).card ≤ c*F ∧
    P.card ≤ c*F*D ∧
    ∀ H, Spans G H P 0 → L*F*D ≤ c * H.edgeFinset.card

def nloss (k c : ℕ) := overhead k*c^(k-1)
def ploss (k c : ℕ) := 7*c^k
def eloss (k c : ℕ) := c*(2*32^k)

/-- The paper's Theorem 1.1, with exact output budgets. The input is an
explicit cited result. No terminal sharing or subset witness is used. -/
theorem pairwise {L F D c N P : ℕ} (hk : 0 < k) (raw : Frame L F D c)
    (hn : nloss k c * (L*F^k) ≤ N) (hp : ploss k c * (D*F^k) ≤ P)
    (low : 1 ≤ P) (cap : P ≤ N^2) :
    ∃ (G : SimpleGraph (Fin N)) (Q : Finset (Fin N × Fin N)), Q.card = P ∧
      ∀ H, Spans G H Q (2*k-1) → L*D*F^k ≤ eloss k c * H.edgeFinset.card := by
  obtain ⟨Y,inst,G,R,n,t,t',p,hard⟩ := raw
  obtain ⟨M,hm,_,Z,inst',J,Q,o⟩ := amplification G R hk
  have card : Fintype.card Z ≤ N := by
    apply o.vertices'.trans
    apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul n (Nat.pow_le_pow_left t' (k-1))))
    apply le_trans _ hn
    change overhead k * _ ≤ _
    unfold nloss
    rw [power hk F,mul_pow]
    exact le_of_eq (by ring)
  have pairs : Q.card ≤ P := by
    apply o.pairs'.trans
    apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul p (Nat.pow_le_pow_left t' (k-1))))
    apply le_trans _ hp
    unfold ploss
    rw [power hk F,power hk c,mul_pow]
    exact le_of_eq (by ring)
  have h : Target false N P (2*k-1) (L*D*F^k : ℕ) (eloss k c : ℝ) := by
    apply pad (P := Q) J (by positivity) (show feasible false N P from ⟨low,cap⟩) card pairs
    intro H sp
    have l : L*D*F^k ≤ eloss k c * H.edgeFinset.card := by
      calc
        _ = L*F*D*F^(k-1) := by rw [power hk F]; ring
        _ ≤ c*M.edgeFinset.card * (terminals R).card^(k-1) :=
            Nat.mul_le_mul (hard M hm) (Nat.pow_le_pow_left t _)
        _ ≤ _ := by unfold eloss; rw [mul_assoc,mul_assoc c (2*32^k)]; exact Nat.mul_le_mul_left _ (o.hard H sp)
    exact_mod_cast l
  obtain ⟨U,T,e,b⟩ := h
  exact ⟨U,T,e,fun H hH => by exact_mod_cast b H hH⟩
end
end History
