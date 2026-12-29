import VFTEmulators.QuotaBudget
namespace VFTEmulators.Aggregate
open Finset Live VFTEmulators.Inter Chrono
open scoped Classical ENNReal
noncomputable section
variable {V B : Type} [DecidableEq V] [DecidableEq B]
  {k d f b L j τ : ℕ} {S : Graph V} (D : View B S k)
  {G : Graph V} {W : Sym2 V → ℝ≥0∞} {H : Sym2 B → Graph V}
  {P : Sym2 B → Fin k → Finset (Finset V)}
local notation "N" => Fintype.card V

variable [Fintype V] [Fintype B]
theorem light {g : List (Sym2 V)} (pk : 0 < k) (pl : 0 < L)
    (hf : 0 < f) (hd : 0 < d) (bound : quotaBase k L f ≤ τ)
    (loc : Local D (32*k*d) g) (eq : g.toFinset = S)
    (simple : ∀ x, s(x,x) ∉ S) (low : S.card < threshold k L) (bnd : 32*k*d ≤ 2*S.card) :
    half D (extras D P τ) d := by
  intro i
  by_cases z : i.val = 0
  · simp [extras,z]
  have sat := saturations D τ (by positivity) loc eq simple i.val
  have lt := tiny pk pl (Nat.pos_of_ne_zero z) hf bound low bnd
  have e : fullPairs D τ i.val = ∅ := by
    by_contra ne
    exact lt.not_ge ((Nat.le_mul_of_pos_left _ (card_pos.mpr
      (nonempty_iff_ne_empty.mpr ne))).trans sat)
  apply le_trans (Nat.mul_le_mul_left _ (bill D i))
  simp [pieces,e]

theorem smallCount {g : List (Sym2 V)} (record : GreedyRecord D.G D.π D.rank D.F f k G W H)
    (pk : 0 < k) (pl : 0 < L) (hf : 0 < f) (hd : 0 < d) (bound : quotaBase k L f ≤ τ)
    (loc : Local D (32*k*d) g) (eq : g.toFinset = S)
    (simple : ∀ x, s(x,x) ∉ S) (size : D.G.card = S.card)
    (low : S.card < threshold k L) (hn : 0 < N) (df : 4*f ≤ d)
    (width : 32*k*d*Fintype.card B ≤ 2*D.G.card+32*k*d*N)
    (dense : 16*k*d*N ≤ D.G.card) : enough D τ d := by
  have bnd : 32*k*d ≤ 2*S.card := by
    rw [← size];nlinarith only [dense,Nat.le_mul_of_pos_right (16*k*d) hn]
  let Z := fun (_ : Sym2 B) (_ : Fin k) => (∅ : Finset (Finset V))
  apply countWith D record pk hd df width dense (P := Z)
  · simp [Z]
  · intro i;simp [Z]
  exact light D pk pl hf hd bound loc eq simple low bnd

end
end VFTEmulators.Aggregate
