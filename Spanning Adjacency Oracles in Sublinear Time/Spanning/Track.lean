import Spanning.MeterBatch

namespace Spanning.Memory.Meter
open Sampling Sampling.Machine Random
variable {n : ℕ} {A : Type} {cap : A → ℕ} {s B : ℕ}

theorem track_bin (m : Machine n) (L : ℕ) {next : ℕ → Meter n A}
    (h : ∀ i, Track cap (next i) (s+1)) : Track cap (bin m L next) s :=
  track_toss _ (fun _ => h _)

theorem track_trial (d : Vertex n → ℕ) (m : Machine n) (b i : ℕ)
    {next : Edge n → Meter n A} {again restart : Meter n A}
    (one : ∀ e, Track cap (next e) (s+4)) (two : Track cap again (s+2))
    (three : Track cap restart (s+4)) : Track cap (trial d m b i next again restart) s := by
  unfold trial
  apply track_toss
  intro z
  apply track_toss
  intro k
  split
  · apply track_item
    intro e
    apply track_toss
    intro u
    split
    · exact one _
    · exact three
  · exact two

theorem track_at (d : Vertex n → ℕ) (m : Machine n) (b L : ℕ)
    {next : Edge n → ℕ → Meter n A}
    (ok : ∀ e q z, z+5*q+1 ≤ B → Track cap (next e q) z)
    (t i : ℕ) (lt : s+5*t ≤ B) :
    Track cap (atBin d m b L next t i) s := by
  induction t generalizing i s with
  | zero => trivial
  | succ t ih =>
    rw [atBin]
    apply track_trial
    · exact fun _ => ok _ _ _ (by omega)
    · exact ih _ (by omega)
    · apply track_bin
      exact fun _ => ih _ (by omega)

theorem track_sweep (d : Vertex n → ℕ) (m : Machine n) (b L : ℕ)
    {next : Option (Edge n) → ℕ → Meter n A}
    (ok : ∀ e q z, z+5*q+1 ≤ B → Track cap (next e q) z)
    (k : ℕ) (x : Option (Edge n)) (t : ℕ) (lt : s+5*t+1 ≤ B) :
    Track cap (sweep d m b L next k x t) s := by
  induction k generalizing s x t with
  | zero => exact ok _ _ _ lt
  | succ k ih =>
    rw [sweep]
    apply track_bin
    intro i
    exact track_at (B := B) _ _ _ _ (fun _ _ _ h => ih _ _ h) _ _ (by omega)

end Spanning.Memory.Meter
