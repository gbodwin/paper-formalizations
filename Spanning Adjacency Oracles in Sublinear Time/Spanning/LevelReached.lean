import Spanning.LevelReadCost
import Spanning.LevelGridCount
import Spanning.LevelReliable

namespace Spanning.Levels
open Finset Shuffle
variable {n k j p : ℕ} {I : Input n} {m : Vertex n → ℕ}

def Ready (I : Input n) (p : ℕ) (m : Vertex n → ℕ) (P : Tape n k → Prop)
    (z : Option (InputData n k)) :=
  ∃ x a, z = some x ∧ realize I p m x = some (plan I a) ∧ P a ∧
    readCost I m x.2 ≤ workUnits I k m*(41+36*Nat.clog 2 n)

theorem ready_clip {x : InputData n k} {M : ℕ} (h : x ∈ tickets I k M)
    {P : Tape n k → Prop} (pass : Passes I p m P x) :
    Ready I p m P (some (clipAll m x)) := by
  obtain ⟨a,e,q⟩ := pass
  exact ⟨_,a,rfl,realize_eq h e,q,read_cost (mem_product.mp h).2 m⟩

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [FloorSemiring K] {r ρ : K}

def threshold (b : Bias K) (j : ℕ) := ⌊((2^j:ℕ):K)*b.p⌋₊

open Classical in
theorem ready_whp (I : Input n) (hn : 2 ≤ n) (le : k+1 ≤ n)
    (h : 1 ≤ r) (e : r^(k+1) = n) (hp : 1 ≤ ρ) :
    let j := Nat.clog 2 n*100
    let m := amount I ρ j
    let p := threshold (selection h) j
    n^93*(univ.filter fun x : Toss I k j m =>
      ¬Ready I p m (Prepared I r ρ j) (generate I k j m x).val).card ≤
      Fintype.card (Toss I k j m) := by
  intro j m p
  have d := ticket_dom (selection h) I k (2^j) j ρ
  have c := count_bad I m hn le p (Prepared I r ρ j) d (prepared_whp I hn le h e hp)
  refine reliable I m hn le (Passes I p m (Prepared I r ρ j)) _ ?_ ?_ c
  · rintro ⟨x,_,eq,_⟩
    contradiction
  · exact fun _ hx => ready_clip hx

end Spanning.Levels
