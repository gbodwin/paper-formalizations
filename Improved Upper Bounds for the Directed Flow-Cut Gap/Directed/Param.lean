import Directed.Compute
namespace Directed.Program
open Finset Witness
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n m D : ℕ} {L A ρ : K}

def ok (n : ℕ) (L A : K) (p : ℕ × ℕ) :=
  let h := p.1
  let r := p.2
  0 < h ∧ h ≤ n ∧ L ≤ 32*A*h ∧ A*(1/L)+1/L ≤ 1/4 ∧
  3*(h:K)*(A*(1/L)+1/L) ≤ 1/2 ∧ 0 < r ∧ r ≤ h ∧
  (n:K)*(r:K)^2 ≤ 4*(h:K)^3 ∧ (h:K)^3 ≤ n*(r:K)^2

instance (n : ℕ) (L A : K) (p : ℕ × ℕ) : Decidable (ok n L A p) := by
  unfold ok
  dsimp only
  infer_instance

def params (n : ℕ) (L A : K) :=
  let xs := List.range (n+1)
  ((xs ×ˢ xs).find? (fun p => decide (ok n L A p))).getD (1,1)

theorem params_spec [FloorSemiring K] (ha : 1 ≤ A) (hl : 1 ≤ L) (hn : L ≤ (n:K))
    (big : (n:K)*(32*A)^3 < L^3) : ok n L A (params n L A) := by
  obtain ⟨h,hh,hhn,h3,hd,hsm,hL⟩ := dimensions ha hl hn big
  obtain ⟨r,hr,hrh,hb,hb'⟩ := balance hh hhn h3
  let xs := List.range (n+1)
  have hp : (h,r) ∈ xs ×ˢ xs := by simp [xs]; omega
  have hok : ok n L A (h,r) := ⟨hh,hhn,hd,hsm,hL,hr,hrh,hb,hb'⟩
  change ok n L A (((xs ×ˢ xs).find? (fun p => decide (ok n L A p))).getD (1,1))
  cases e : (xs ×ˢ xs).find? (fun p => decide (ok n L A p)) with
  | none => exact (by simpa [hok] using List.find?_eq_none.mp e (h,r) hp : False).elim
  | some p => simpa using List.find?_some e
end Directed.Program
