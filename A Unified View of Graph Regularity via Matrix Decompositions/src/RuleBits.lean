import RuleCap
import WTExecute
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Rule
open Algorithmic Learn Algorithmic.Quad
variable {V : Type} [Fintype V] (rule : Rule V)
open Cost (Rewards Bits plays playSize weightSize)
variable [Nonempty V] (A : Mat V) (τ : ℝ) (Q : Mat V → Cut V) (κ : ℕ)
theorem outer (r : ℕ) : Rewards (reward A τ Q (certificate rule Q κ) r) (Fintype.card V) := by
  intro z hz i
  let M := had A (trial A τ Q z r).F
  let w := certificate rule Q κ M
  have hw : Prob w := choose_prob rule _ _ _
  let c := ⌊w i / weights z i⌋₊
  refine ⟨c,?_,rfl⟩
  have le := (le_div_iff₀ (weights_pos hz i)).mp
    (Nat.floor_le (div_nonneg (hw.1 i) (weights_pos hz i).le))
  have on : w i ≤ 1 := (single_le_sum (f := w) (fun k _ => hw.1 k) (mem_univ i)).trans_eq hw.2
  have g : (c:ℝ)*unif V i ≤ 1 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hz.1 i)) (Nat.cast_nonneg c)).trans (le.trans on)
  rw [unif,mul_one_div,div_le_iff₀ (by positivity),one_mul] at g
  exact_mod_cast g
variable {A τ}
theorem weighted (r t : ℕ) (i : V) :
    Bits (weightSize (Fintype.card V) t) (weights (state A τ Q (certificate rule Q κ) r t) i) := by
  have hu : Bits (Fintype.card V) (unif V i) :=
    ((Bits.one (b := 0)).div (Bits.nat (le_refl (Fintype.card V)))).mono (by omega)
  exact (plays (outer rule A τ Q κ r) t i).add hu

def finalSize (n : ℕ) := weightSize n (trials n)
theorem initialSize {D : Output V} (h : initial rule A τ Q κ = some D) :
    D.len ≤ Fintype.card V ∧ ∀ i, Bits (finalSize (Fintype.card V)) (D.e i) := by
  unfold initial at h
  dsimp only at h
  split at h
  · rename_i hs
    have hr := mem_filter.mp (Finset.min'_mem _ hs)
    have ht := mem_filter.mp (Finset.min'_mem _ hr.2)
    obtain rfl := Option.some.inj h
    refine ⟨(mem_Icc.mp hr.1).2,fun i => ?_⟩
    exact (weighted rule (A := A) (τ := τ) Q κ _ _ i).mono
      (by have t := (mem_range.mp ht.1).le; unfold finalSize weightSize playSize; gcongr)
  · contradiction

theorem ready {c q b : ℕ} {Z : Option (TableRun.Data V)}
    (fit : TableRun.Fits (initial rule A τ Q κ) Z)
    (cap : Fast.Cap (initial rule A τ Q κ) c q)
    (h : finalSize (Fintype.card V) ≤ b) :
    WT.Ready (Fintype.card V) b c q Z := by
  apply WT.ready_of_fits fit cap
  intro v e
  have g := initialSize rule Q κ e
  exact ⟨g.1,fun i => (g.2 i).mono h⟩

end GraphRegularity.Rule
