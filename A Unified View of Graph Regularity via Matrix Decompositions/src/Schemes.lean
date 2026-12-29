import Balance
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Ratio
open Calibrated Algorithmic Algorithmic.Quad Algorithmic.Fast GraphRegularity.Dynamic
variable {V : Type} [Fintype V]

abbrev Solver (V : Type) := (ℕ → Prop) → Bool → Finset V
def additive (A : Mat V) (loss : ℝ) (solve : Solver V) (ok : ℕ → Prop) (b : Bool) :=
  ok (solve ok b).card ∧ ∀ S : Finset V, ok S.card →
    signed b (Dynamic.score A S) ≤ signed b (Dynamic.score A (solve ok b)) + loss

def relative (A : Mat V) (ε : ℝ) (solve : Solver V) (ok : ℕ → Prop) :=
  ∀ S : Finset V, ok S.card →
    (1-ε)*Dynamic.score A S ≤ Dynamic.score A (solve ok true)

def schemes (A : Mat V) (ε loss : ℝ) (solve : Solver V) :=
  additive A loss solve free true ∧ additive A loss solve (bis V) true ∧
  additive A loss solve (bis V) false ∧ relative A ε solve free ∧ relative A ε solve (bis V)

theorem relative_max {A : Mat V} {ε l m : ℝ} {f : Solver V} {ok : ℕ → Prop}
    (he : 0 < ε) (hu : ε ≤ 1) (hl : l ≤ ε*m/2)
    (ha : additive A l f ok true)
    {T : Finset V} (ht : ok T.card) (high : m/2 ≤ Dynamic.score A T) :
    relative A ε f ok := by
  intro S hs
  have a : Dynamic.score A S ≤ Dynamic.score A (f ok true) + l := ha.2 S hs
  have b : Dynamic.score A T ≤ Dynamic.score A (f ok true) + l := ha.2 T ht
  rcases le_total (m/2) (Dynamic.score A S) with h|h
  · linarith only [mul_le_mul_of_nonneg_left h he.le,a,hl]
  · linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hu),b,high,hl]

theorem bundle {A : Mat V} {ε l m : ℝ} {f : Solver V}
    (he : 0 < ε) (hu : ε ≤ 1) (hl : l ≤ ε*m/2)
    (solve : ∀ (ok : ℕ → Prop) (b : Bool) (S : Finset V), ok S.card →
      ok (f ok b).card ∧ signed b (Dynamic.score A S) ≤ signed b (Dynamic.score A (f ok b)) + l)
    {T : Finset V} (ht : bis V T.card) (high : m/2 ≤ Dynamic.score A T) :
    schemes A ε l f := by
  have ad (ok : ℕ → Prop) (b : Bool) (h : ok T.card) : additive A l f ok b :=
    ⟨(solve ok b T h).1,fun S hs => (solve ok b S hs).2⟩
  exact ⟨ad free true trivial,ad _ true ht,ad _ false ht,
    relative_max he hu hl (ad free true trivial) trivial high,
    relative_max he hu hl (ad _ true ht) ht high⟩

variable [Nonempty V] {Q : Mat V → Cut V} {κ a s : ℕ} {ε C w : ℝ} {A : Mat V}

theorem calibrated (he : 0 < ε) (hw : 0 < w) (hq : Oracle.Guarantee Q κ)
    (ok : ℕ → Prop) (b : Bool) (S : Finset V) (hs : ok S.card) :
    let T := run A (tol κ ε w) Q κ ok b
    ok T.card ∧ signed b (Dynamic.score A S) ≤ signed b (Dynamic.score A T) + ε*w/2 := by
  have h := works A (tol κ ε w) Q κ (by unfold tol; positivity) hq ok b S hs
  rw [show (4*(κ:ℝ)+1)*tol κ ε w = ε*w/2 by unfold tol; field_simp] at h
  exact h

theorem corollary17 (vec : ∀ M : Mat V, VectorEstimate M)
    (hk : 0 < κ) (hq : Oracle.Guarantee Q κ)
    (hn : ∀ p, 0 ≤ A p) (hz : ∀ i, A (i,i) = 0) (hm : 0 < m A)
    (he : 0 < ε) (hu : ε ≤ 1) (ha : 0 < a) (hc : 2*C*(4*κ+1) ≤ a)
    (hs : 9*(a:ℝ)^2 / ε^2 ≤ s) (pr : paper A s C) :
    let τ := tol κ ε (m A)
    schemes A ε (ε*m A/2) (run A τ Q κ) ∧
    Cap (initial A τ Q κ) (Fast.factor κ a) ⌈2/ε⌉₊ := by
  obtain ⟨T,ht,hg⟩ := half A hn hz
  exact ⟨bundle he hu le_rfl (calibrated he hm hq) ht hg,
    cap vec hk hq hm he ha hc (Nat.le_ceil _) (enough he hu hs) ((prefix_iff A s C).mp pr)⟩

end GraphRegularity.Ratio
