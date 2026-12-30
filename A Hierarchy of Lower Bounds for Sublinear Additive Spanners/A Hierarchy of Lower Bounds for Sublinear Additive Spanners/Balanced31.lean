import CapLong
import Invoice
import Basin
set_option autoImplicit false
open Hierarchy Hierarchy.Upper Hierarchy.Upper.Promote
open scoped Classical
noncomputable section
namespace Balanced
variable {V : Type} [Fintype V] {K R : ℕ}

def Valid (G S : SimpleGraph V) (K R : ℕ) :=
  LongGuarantee G S K R ∧
  Review36.Covers G S K R (Peel.coefficient K) (FullBlock.rate K R) ∧
  Wide36.Range G S K R

theorem per_history (G : SimpleGraph V) (s : History V) (hk : 2 ≤ K) (hr : 4 ≤ R) :
    ∃ S : SimpleGraph V, Valid G S K R ∧
      (S.edgeFinset.card:ℝ) ≤ C * bill (input G) K (R-4) s := by
  by_cases big : 8*R ≤ K
  · obtain ⟨D,c,⟨T⟩⟩ := capped (input G) s hk hr
    have g := T.longGuarantee big hk hr
    refine ⟨_,⟨g,Review36.read_fixed hk g,Wide36.capGraph T hk hr⟩,
      (Nat.cast_le.mpr ((edges _ _).trans c)).trans ?_⟩
    exact bill_bound (input G) s hk hr (Promote.weight R) (fun i _ => trimmed hr i)
  obtain ⟨D,c,⟨T⟩⟩ := Promote.assemble (input G) s hk R
  have g := T.longGuarantee hk hr
  refine ⟨_,⟨g,Review36.read_fixed hk g,Wide36.graph T hk hr⟩,
    (Nat.cast_le.mpr ((edges _ _).trans c)).trans ?_⟩
  exact bill_bound (input G) s hk hr (factor R) (fun i hi => inflated hr (by omega))

/-- One output per history before any pair, scale, or admissible accuracy is chosen.
The only change to the printed sampling law is clipping illegal conditional rates. -/
theorem balanced (G : SimpleGraph V) (hn : 0 < Fintype.card V) (hk : 2 ≤ K) (hr : 4 ≤ R) :
    let n := Fintype.card V
    let lim := 6 * C * K * Z n K R
    (∃ S : SimpleGraph V, Valid G S K R ∧ (S.edgeFinset.card:ℝ) ≤ lim) ∧
    (∃ S : History V → SimpleGraph V, (∀ s, Valid G (S s) K R) ∧
      chain (p n K R) K (fun s => ((S s).edgeFinset.card:ℝ)) ≤ lim) := by
  intro n lim
  choose S fit cost using fun s => per_history G s hk hr
  have bound : chain (p n K R) K (fun s => ((S s).edgeFinset.card:ℝ)) ≤ lim := by
    refine (bounded (input G) hn hk hr _ cost).trans ?_
    have a : (n:ℝ) ≤ Z n K R := by rw [← size_eq hr];exact lower hn _ _
    have b : 2 ≤ (K:ℝ) := by exact_mod_cast hk
    have c : 0 ≤ Z n K R := le_trans (by positivity) a
    unfold lim
    rw [show 6*C*(K:ℝ)*Z n K R = C*(6*K*Z n K R) by ring]
    apply mul_le_mul_of_nonneg_left _ (by linarith [four])
    linarith only [mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ (K:ℝ)+2),
      mul_le_mul_of_nonneg_right b c]
  refine ⟨?_,S,fit,bound⟩
  by_contra! h
  have t : chain (p n K R) K (fun _ : History V => (⌊lim⌋₊:ℝ)+1) ≤
      chain (p n K R) K (fun s => ((S s).edgeFinset.card:ℝ)) := by
    apply Promote.compare _ (rate_ok hn (by unfold sizeTerm;positivity) _)
    intro s
    have z := h (S s) (fit s)
    have b : ⌊lim⌋₊ < (S s).edgeFinset.card :=
      (Nat.floor_lt (by have hc : 0 ≤ C := by linarith [four]
                        unfold lim Z Review36.size
                        positivity)).mpr z
    exact_mod_cast b
  rw [constant] at t
  exact (Nat.lt_floor_add_one lim).not_ge (t.trans bound)
end Balanced
end
