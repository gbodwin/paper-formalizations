import VFTEmulators.RejectBackup
namespace VFTEmulators.Reject
open Finset VFTEmulators.Inter Chrono FilterFan
open scoped Classical ENNReal
noncomputable section
variable {V : Type} [DecidableEq V] {S : Graph V}
  {d f τ : ℕ} {x y u v z : V}

variable {G H : Graph V} {w : Weight V} {c : ℝ≥0∞}
theorem suppressHit (B : Fin f → Finset V) (sep : Pairwise (fun i j => Disjoint (B i) (B j)))
    (legs : ∀ i, route G H w c y v (B i))
    (safe : ∀ i, x ∉ B i ∧ z ∉ B i)
    (label : w y v = c) (vy : Adj G y v) (hit : Adj H y x)
    (xz : link G H w c x z) (zv : link G H w c z v)
    (zx : w z x ≤ c) (vz : w v z ≤ c) :
    covered G H w f 5 y v := by
  intro F sz hy hv
  rw [label]
  by_cases clear : ∃ i, Disjoint (B i) F
  · obtain ⟨i,h⟩ := clear
    exact rescue (legs i) h hy hv
  push Not at clear
  have hx := exhausted B sep clear sz (fun i => (safe i).1)
  have hz := exhausted B sep clear sz (fun i => (safe i).2)
  have via := (tri G w F y v x).trans (add_le_add ((edge w hy hv vy).trans_eq label)
    ((tri G w F v z x).trans (add_le_add ((edge w hv hz zv.1.rev).trans vz)
      ((edge w hz hx xz.1.rev).trans zx))))
  apply (tri H _ F y x v).trans
  apply (add_le_add ((edge _ hy hx hit).trans via)
    ((tri H _ F x z v).trans (add_le_add (stepCost xz hx hz) (stepCost zv hz hv)))).trans
  exact le_of_eq (by push_cast; ring)

end
end VFTEmulators.Reject
