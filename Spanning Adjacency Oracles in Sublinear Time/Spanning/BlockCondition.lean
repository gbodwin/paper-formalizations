import Spanning.BlockGap

namespace Spanning.Lower.Trial
open Finset
variable {n b m p q k : ℕ} {X Y : Type} (D : Trial n b m X Y)
abbrev Sample (X : Type) (b m : ℕ) := X × Test b m

def context (w : Sample X b m) : Fin b × Y := (w.2.1,D.outside w.1 w.2.1)

def score (I : X → Test b m → Input n) (R : ReaderTree n q) (w : Sample X b m) : ℕ :=
  if ((R (D.edge w.1 w.2).1 (D.edge w.1 w.2).2).run (I w.1 w.2)).1 then 1 else 0

def sumAt (I : X → Test b m → Input n) (Q : Fin b → Y → ReaderTree n q)
    (w : Sample X b m) := D.score I (Q (D.context w).1 (D.context w).2) w

theorem totalAt (I : X → Test b m → Input n) (Q : Fin b → Y → ReaderTree n q)
    (worlds : Finset X) :
    (∑ w ∈ worlds ×ˢ univ, D.sumAt I Q w) =
    ∑ x ∈ worlds, (univ.filter fun z => D.ask Q x z (I x z) = true).card := by
  rw [sum_product]
  apply sum_congr rfl
  intro x _
  exact (Spanning.Lower.filter_sum univ (fun z => D.ask Q x z (I x z) = true)).symm

variable [DecidableEq Y]

def group (worlds : Finset X) (y : Fin b × Y) : Finset (Sample X b m) :=
  (worlds ×ˢ univ).filter fun w => D.context w = y

theorem restrictAt (I : X → Test b m → Input n) (Q : Fin b → Y → ReaderTree n q)
    (worlds : Finset X) (y : Fin b × Y) :
    (∑ w ∈ D.group worlds y, D.sumAt I Q w) =
      ∑ w ∈ D.group worlds y, D.score I (Q y.1 y.2) w := by
  apply sum_congr rfl
  intro w hw
  rw [sumAt,(mem_filter.mp hw).2]

/-- Localization after averaging. One block with one fixed exterior and
one decoder has a conditional distinguishing advantage at least 1/6. -/
theorem fixed_exterior (s : Scheme n p q) (bp : 0 < b) (mp : 0 < m)
    (sparse : 12*k ≤ b*m) (few : 48*p ≤ b) (worlds : Finset X) (live : worlds.Nonempty)
    (base_ok : ∀ x ∈ worlds, 2*s.coins.card ≤ 3*(wins s (D.base x) k false).card)
    (planted_ok : ∀ x ∈ worlds, ∀ z,
      2*s.coins.card ≤ 3*(wins s (D.plant x z) k false).card) :
    ∃ y : Fin b × Y, (D.group worlds y).Nonempty ∧ ∃ R : ReaderTree n q,
      (D.group worlds y).card + 6*(∑ w ∈ D.group worlds y, D.score (fun x _ => D.base x) R w)
       ≤ 6*(∑ w ∈ D.group worlds y, D.score D.plant R w) := by
  classical
  obtain ⟨Q,h⟩ := D.distinguish s sparse few worlds base_ok planted_ok
  let U : Finset (Sample X b m) := worlds ×ˢ univ
  let L := D.sumAt (fun x _ => D.base x) Q
  let H := D.sumAt D.plant Q
  have size : U.card = worlds.card*(b*m) := by simp [U,Test]
  have pos : U.Nonempty := card_pos.mp (by
    rw [size]; exact Nat.mul_pos (card_pos.mpr live) (Nat.mul_pos bp mp))
  have total : U.card + 6*(∑ w ∈ U, L w) ≤ 6*(∑ w ∈ U, H w) := by
    rw [size]
    unfold U L H
    rw [totalAt,totalAt]
    exact h
  let G := U.image D.context
  have sums (f : Sample X b m → ℕ) :
      (∑ y ∈ G, ∑ w ∈ D.group worlds y, f w) = ∑ w ∈ U, f w :=
    sum_fiberwise_of_maps_to (fun _ hx => mem_image_of_mem D.context hx) f
  have cards : (∑ y ∈ G, (D.group worlds y).card) = U.card := by
    simpa using sums (fun _ => 1)
  by_contra no
  have gap (y : Fin b × Y) (e : y ∈ G) :
      6*(∑ w ∈ D.group worlds y, H w) <
      (D.group worlds y).card + 6*(∑ w ∈ D.group worlds y, L w) := by
    obtain ⟨w,hw,eq⟩ := mem_image.mp e
    unfold H L
    rw [restrictAt,restrictAt]
    exact lt_of_not_ge (fun g => no ⟨y,⟨w,mem_filter.mpr ⟨hw,eq⟩⟩,Q y.1 y.2,g⟩)
  have bad := sum_lt_sum_of_nonempty (pos.image D.context) gap
  rw [sum_add_distrib,← mul_sum,← mul_sum,cards,sums,sums] at bad
  exact (not_lt_of_ge total) bad

end Spanning.Lower.Trial
