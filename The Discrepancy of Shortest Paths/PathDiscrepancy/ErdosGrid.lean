import PathDiscrepancy.ErdosRMS

namespace PathDiscrepancy.PointLine
open Finset
variable {V I : Type*} [DecidableEq V]

theorem full_columns (P : Finset I) (U : Finset V) (row : I → Finset V)
    (proj : V → ℕ) (pt : I → ℕ → V) (a d L : I → ℕ) (h m C B : ℕ)
    (large : C < m) (prime : Nat.Prime (2*h+1))
    (lo : m^3 ≤ 2*h+1) (hi : 2*h+1 ≤ 2*m^3)
    (sub : ∀ i ∈ P, row i ⊆ U)
    (span : ∀ i ∈ P, row i = (range (L i)).image (pt i))
    (ap : ∀ i ∈ P, ∀ j < L i, proj (pt i j) = a i + d i * j)
    (width : ∀ i ∈ P, 0 < d i ∧ d i * (L i-1) < m^6)
    (lengths : ∀ i ∈ P, m^4 ≤ C*(L i-1) ∧ L i ≤ C*m^4)
    (size : P.card = m^12) (equal : U.card = P.card)
    (threshold : B*((C+1)^2+1)^3 < m^3) :
    ∃ c, B*(RMS.squares P row U c)^3 < U.card^4 := by
  obtain ⟨c,hc⟩ := Residue.square P U row proj pt a d L h m C large prime lo hi
    sub span ap width lengths
  exact ⟨c,by rw [equal]; exact obstruction size threshold hc⟩

end PathDiscrepancy.PointLine
