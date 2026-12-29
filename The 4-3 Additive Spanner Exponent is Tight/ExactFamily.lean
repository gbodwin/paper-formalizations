import Additive
/-! The precise family from page 14, with only the listed turns removed. -/
namespace ExactFamily
open AdditiveLB AdditiveLB.Exact SimpleGraph
variable {V P : Type} {k : ℕ} (B : Base V P k)

theorem distinguish (hk : 0 < k) (T U : Set (P × P)) (r : P × P)
    (on : r ∉ T) (off : r ∈ U) :
    (paper B T).edist (src B r hk) (tgt B r hk) = ↑(cost k) ∧
    ↑(cost k+(2*k-1)) ≤ (paper B U).edist (src B r hk) (tgt B r hk) :=
  ⟨claim_six B r T hk on,claim_seven B r U hk off⟩

theorem masks (hk : 0 < k) : Function.Injective (paper B) := by
  have inc {T U : Set (P × P)} (eq : paper B T = paper B U) : U ⊆ T := by
    intro r off
    by_contra on
    obtain ⟨d,h⟩ := distinguish B hk T U r on off
    rw [eq] at d
    rw [d,ENat.natCast_le_natCast] at h
    omega
  exact fun _ _ h ↦ Set.Subset.antisymm (inc h.symm) (inc h)

theorem family_size [Fintype P] (hk : 0 < k) :
    Nat.card (Set.range (paper B)) = 2^(Fintype.card P ^ 2) := by
  rw [Nat.card_range_of_injective (masks B hk),Nat.card_eq_fintype_card,
    Fintype.card_set,Fintype.card_prod,sq]

/-- Accuracy is needed only on these graphs and their designated pairs. -/
theorem bits [Fintype P] (hk : 0 < k) {b : ℕ}
    (encode : SimpleGraph (Node V P k) → Bits b)
    (decode : Bits b → P × P → Option ℝ)
    (e : ℝ) (gap : 2*e < ((2*k-1 : ℕ) : ℝ))
    (ok : ∀ (T : Set (P × P)) (r : P × P),
      let d := (paper B T).edist (src B r hk) (tgt B r hk)
      match decode (encode (paper B T)) r with
      | none => d = ⊤
      | some z => ∃ j : ℕ, d = ↑j ∧ |z-(j:ℝ)| ≤ e) :
    Fintype.card P ^ 2 ≤ b := by
  have inc {T U : Set (P × P)} (eq : encode (paper B T) = encode (paper B U)) : U ⊆ T := by
    intro r off
    by_contra on
    obtain ⟨d,h⟩ := distinguish B hk T U r on off
    have u := ok U r
    have t := ok T r
    rw [eq] at t
    cases ans : decode (encode (paper B U)) r with
    | none => simp [ans,d] at t
    | some z =>
      simp only [ans,d,ENat.natCast_inj] at t
      simp only [ans] at u
      obtain ⟨i,hi,a⟩ := t
      obtain ⟨j,hj,c⟩ := u
      rw [hj,ENat.natCast_le_natCast,hi] at h
      have le : (i:ℝ) + ((2*k-1 : ℕ) : ℝ) ≤ j := by exact_mod_cast h
      linarith [(abs_le.mp a).2,(abs_le.mp c).1]
  have inj : Function.Injective (fun T ↦ encode (paper B T)) :=
    fun _ _ h ↦ Set.Subset.antisymm (inc h.symm) (inc h)
  have lo := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_set,Fintype.card_prod,← sq] at lo
  by_contra! h
  have t := Nat.pow_le_pow_right (by decide : 0 < 2) (show b+1 ≤ Fintype.card P ^ 2 from h)
  have := count b
  omega
end ExactFamily
