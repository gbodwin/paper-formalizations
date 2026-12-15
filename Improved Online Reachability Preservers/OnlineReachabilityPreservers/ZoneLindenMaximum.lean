import OnlineReachabilityPreservers.ZoneLindenOptimal

/-! An optimum exists with positive area and mass. Empty rectangles have score zero. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Linden
open Finset SharedBins Kestrel
variable {n p M k r q t : ℕ} {half : Bool} {rows : Fin p → List (Fin n)}
  {C : Finset (Fin n)} {B : Finset (Fin p)}

theorem existsOptimal (hn : 0 < n) (hp : 0 < p) (pos : 0 < mass rows) :
    ∃ (C : Finset (Fin n)) (B : Finset (Fin p)),
      0 < C.card ∧ 0 < B.card ∧ 0 < mass (box rows C B) ∧ Optimal rows C B := by
  let score := fun z : Finset (Fin n) × Finset (Fin p) =>
    (mass (box rows z.1 z.2) : ℚ)^2 / (z.1.card * (z.2.card:ℚ))
  obtain ⟨⟨C,B⟩,_,best⟩ := exists_max_image univ score univ_nonempty
  have good : 0 < score (C,B) := by
    apply lt_of_lt_of_le _ (best (univ,univ) (mem_univ _))
    simp only [score,whole,card_univ,Fintype.card_fin]
    positivity
  simp only [score] at good
  have pc : 0 < C.card := Nat.pos_of_ne_zero fun h => by simp [h] at good
  have pb : 0 < B.card := Nat.pos_of_ne_zero fun h => by simp [h] at good
  have pm : 0 < mass (box rows C B) := Nat.pos_of_ne_zero fun h => by simp [h] at good
  refine ⟨C,B,pc,pb,pm,?_⟩
  intro S T
  by_cases ps : 0 < S.card
  · by_cases pt : 0 < T.card
    · have h := best (S,T) (mem_univ _)
      simp only [score] at h
      rw [div_le_div_iff₀ (by positivity) (by positivity),mul_comm _ (C.card * (B.card:ℚ)),
        mul_comm _ (S.card * (T.card:ℚ))] at h
      exact_mod_cast h
    have ht : T = ∅ := card_eq_zero.mp (by omega)
    simp [ht,box,mass]
  have hs : S = ∅ := card_eq_zero.mp (by omega)
  simp [hs,box,mass]

end OnlineReachabilityPreservers.Linden
