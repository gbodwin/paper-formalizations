import ProductLaw
namespace BH.Source
open MeasureTheory
variable {X Y : Type} [MeasurableSpace X] {m n : ℕ}

def retain (h : m ≤ n) (w : Space n X) : Space m X :=
  fun i => w ⟨i.val, by omega⟩

theorem prefix_law (μ : Measure X) [IsProbabilityMeasure μ] (h : m ≤ n) :
    MeasurePreserving (retain h) (law n μ) (law m μ) := by
  induction h with
  | refl => exact MeasurePreserving.id _
  | @step n le ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1+1) => X) (Fin.last (n+1))
    have hp : MeasurePreserving e (law (n+1) μ) (μ.prod (law n μ)) :=
      measurePreserving_piFinSuccAbove (fun _ => μ) (Fin.last (n+1))
    have eq : @retain X m (n+1) (Nat.le.step le) = retain le ∘ Prod.snd ∘ e := by
      funext w i
      change w _ = w ((Fin.last (n+1)).succAbove ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_succ le)⟩)
      rw [Fin.succAbove_last_apply]
      rfl
    rw [eq]
    exact ih.comp (measurePreserving_snd.comp hp)

omit [MeasurableSpace X] in
theorem prefix_draw (h : m ≤ n) (f : X → Y) (w : Space n X) (i : ℕ) (hi : i ≤ m) :
    draws m f i (retain h w) = draws n f i w := by
  simp [draws,retain,pick,show i < m+1 by omega,show i < n+1 by omega]

theorem prefix_event (μ : Measure X) [IsProbabilityMeasure μ] (h : m ≤ n)
    (A : Set (Space m X)) (ha : MeasurableSet A) :
    law n μ (retain h ⁻¹' A) = law m μ A :=
  (prefix_law μ h).measure_preimage ha.nullMeasurableSet
end BH.Source
