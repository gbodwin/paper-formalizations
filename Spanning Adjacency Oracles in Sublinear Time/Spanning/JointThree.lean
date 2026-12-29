import Spanning.OutputThree

namespace Spanning.Color
open Finset
variable {n D C r : ℕ} {G : Graph (Vertex n)}

open Classical in
noncomputable def exception3 (G : Graph (Vertex n)) (D C r : ℕ) :=
  (runs G D C r).filter fun z => ¬ outcome G D C r z

theorem missed_bound (c : Vertex n → Vertex n)
    (dp : 0 < D) (cp : 0 < C) (rp : 0 < r)
    (upper : ∀ v, deg G v ≤ C*D) :
    2^(25*Nat.clog 2 n) * (failures G c D r (samples n C r)).card ≤
      n^2 * (pool G (samples n C r)).card := by
  have h := hit_all (G := G) c dp cp rp upper (100*Nat.clog 2 n)
  rw [Fintype.card_fin] at h
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 25*Nat.clog 2 n ≤ 100*Nat.clog 2 n by omega))).trans h

theorem claim_4_3 (s : Simple G) (hn : 1 < n)
    (dp : 0 < D) (cp : 0 < C) (rp : 0 < r) (b : r ≤ C*D)
    (lower : ∀ v, D ≤ C*deg G v) (upper : ∀ v, deg G v ≤ C*D) :
    2^(25*Nat.clog 2 n) * (exception3 G D C r).card ≤
      (n+1+n^2) * (runs G D C r).card := by
  classical
  have lo : ∀ v, D ≤ C*(hood G v).card :=
    fun v => (lower v).trans (Nat.mul_le_mul_left _ (deg_le _ _))
  have scale : D ≤ C*n := by
    let v : Vertex n := ⟨0,by omega⟩
    have h := (lo v).trans (Nat.mul_le_mul_left C (card_le_univ _))
    rwa [Fintype.card_fin] at h
  have hx := centers_ok G (by simpa using hn) dp cp lo
  rw [Fintype.card_fin] at hx
  let Y := fun w => failures G (centers G D C w) D r (samples n C r)
  have hy : ∀ w ∈ words (Vertex n) (range D), 2^(25*Nat.clog 2 n)*(Y w).card ≤
      n^2 * (pool G (samples n C r)).card :=
    fun w _ => missed_bound _ dp cp rp upper
  apply le_trans _ (trials_bound hx hy)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro z hz
  obtain ⟨live,no⟩ := mem_filter.mp hz
  by_contra h
  obtain ⟨a,e⟩ := trials_safe live h
  exact no (three_good s hn scale b live a e)

end Spanning.Color
