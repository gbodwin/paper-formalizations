import VFTEmulators.ScanGeneric
namespace VFTEmulators.Gadget
open Finset N FilterFan
open scoped Classical ENNReal
noncomputable section
variable {m p d b : ℕ} (J : Net m) (R : Finset (Coin (N m p)))

abbrev Omega (m p s : ℕ) := Length.Tape (N m p) (s^42) 3
theorem exceptional {s : ℕ} (pos : 0 < s)
    (small : s*(riskSet J p s).card ≤ 24684000000 * total (Coin (N m p)) (s^84))
    (safe : ∀ z : Sample m p s, z ∉ riskSet J p s → forcesMass J (winners J z) s) :
    ∃ E : Finset (Omega m p s), s*E.card ≤ 24684000000 * Fintype.card (Omega m p s) ∧
      ∀ t ∉ E, ∀ b : ℕ, 3*m+6 < b → outcome J b (Length.full (pow_pos pos 42) t) s := by
  have le (i : Coin (N m p)) : slots s i ≤ s^84 :=
    Nat.pow_le_pow_right pos (by unfold tax;split <;> decide)
  obtain ⟨E,rare,yes⟩ := inheritRisk (pow_pos pos 84) le (productLaw (pow_pos pos 42) (rank J))
    (potential J p) (fun B => forcesMass J B s) (riskSet J p s) small safe
  refine ⟨E,rare,?_⟩
  intro t h b big
  apply transferMass J _ _ big
  have eq : picked J (Length.full (pow_pos pos 42) t) =
      select (potential J p) (fun t : Omega m p s => winsAt (rank J) (Length.full (pow_pos pos 42) t)) t := by
    ext;simp [picked,select]
  rw [eq];exact yes t h

theorem genericLengthThree {s : ℕ} (hs : 65 ≤ s) (dvd : 3 ∣ s) :
    (s^42)^3 = 3 * Fintype.card (N (s^40) (pad s)) ∧
    3*s^40 + 6 < 96*s^42 ∧
    ∃ J : Net (s^40), Far J (pad s) ∧ Cap J (s^5) ∧ s^40*s^5 ≤ 2*J.card ∧
      ((queue J (pad s)).Pairwise fun e g => W J e ≤ W J g) ∧
      (∃ E : Finset (Omega (s^40) (pad s) s),
        s*E.card ≤ 24684000000 * Fintype.card (Omega (s^40) (pad s) s) ∧
        ∀ t ∉ E, ∀ b : ℕ, 3*s^40+6 < b →
          outcome J b (Length.full (pow_pos (by omega : 0 < s) 42) t) s) := by
  obtain ⟨size,cap,J,far,deg,dense,risk,safe⟩ := lengthThree hs dvd
  exact ⟨size,cap,J,far,deg,dense,permitted J,exceptional J (by omega : 0 < s) risk
    (fun z h => (safe z h).1)⟩

end
end VFTEmulators.Gadget
