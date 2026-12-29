import PathDiscrepancy.Chunks
import PathDiscrepancy.ResiduePairs

/-! Apply the same point signing to all arithmetic projections. -/
namespace PathDiscrepancy.Residue
open Finset

def progression (p a d j : ℕ) := (a + d*j) % p

theorem visits {p d : ℕ} (hp : p.Prime) (a : ℕ) (pos : 0 < d) (lt : d < p) :
    Visits (progression p a d) p := by
  have co : Nat.Coprime p d := hp.coprime_iff_not_dvd.mpr
    (fun h => lt.not_ge (Nat.le_of_dvd pos h))
  refine ⟨fun _ => Nat.mod_lt _ hp.pos,?_⟩
  intro b i hi j hj eq
  have t : a + d*(b+i) ≡ a + d*(b+j) [MOD p] := eq
  have u : b+i ≡ b+j [MOD p] :=
    Nat.ModEq.cancel_left_of_coprime co (Nat.ModEq.add_left_cancel' a t)
  have v : i % p = j % p := Nat.ModEq.add_left_cancel' b u
  rwa [Nat.mod_eq_of_lt (mem_range.mp hi),Nat.mod_eq_of_lt (mem_range.mp hj)] at v

theorem line (a d h L : ℕ) (hp : Nat.Prime (2*h+1)) (pos : 0 < d) (lt : d < 2*h+1)
    (c : ℕ → Bool) :
    let p := 2*h+1
    let S := tailSet (progression p a d) p (L/p) (L%p)
    (∑ j ∈ range L, sign (shade h c (progression p a d j))) =
      ((L/p:ℕ):ℤ) + incidence S (2*h) +
        ∑ j ∈ range h, imbalance h S j * sign (c j) := by
  intro p S
  have v := visits hp a pos lt
  have eq := v.sum (L/p) (L%p) (Nat.mod_lt L hp.pos).le (fun i => sign (shade h c i))
  rw [Nat.div_add_mod,period,decompose h c S (v.sub _ _),mul_one,← add_assoc] at eq
  exact eq

end PathDiscrepancy.Residue
