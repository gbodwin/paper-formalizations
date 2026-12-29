import Cost.Quote
import Directed.PathCost
namespace Directed.Serial
open Finset Maker Adaptive Difference Ties
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    {K : ℕ} {P : Finset (Pair V)} {U : Finset V} {w : Family V} {B : ℚ}

def pathRate (n : ℕ) := pathPrice (2*n+1)
def stageFee (n : ℕ) := cost n+n^2*(numeric n + probes n * pathRate n)


variable (past : List (Finset V)) (log : Log V)

def native (K : ℕ) (P : Finset (Pair V)) (U : Finset V) (w : Family V) (B : ℚ) :=
  let n := Fintype.card V
  let z := (Program.cache ((ordered P).map Subtype.val) (machine G K U w B)).read
  let fresh := fun j => if j ∈ P then quote K U (z j)
    else propose (policy G) past log P U w B j
  let y := Online.cache P fresh
  let b := booth n (wires P U (table K w)) (wires P U (table K y))
  let o := if b.1 then (y,4*B) else (w,B)
  (o,b.2+∑ j ∈ P, ((z j).gates+(z j).paths*pathRate n))

theorem native_spec (s : Ready G K P U w B) (hk : 0 < K) (kn : K ≤ Fintype.card V) :
    let n := Fintype.card V
    let v := native G past log K P U w B
    v.1 = Ties.cached (policy G) past log (logarithmic n) P U w B ∧ v.2 ≤ stageFee n := by
  intro n v
  have e : (fun j => if j ∈ P then quote K U (machine G K U w B j)
    else propose (policy G) past log P U w B j) =
      propose (policy G) past log P U w B := by
    funext j
    split
    next m => exact (machine_spec G s hk kn past log ⟨j,m⟩).1
    rfl
  have t : (∑ j ∈ P, ((machine G K U w B j).gates+(machine G K U w B j).paths*pathRate n))
      ≤ n^2*(numeric n + probes n*pathRate n) := by
    calc
      _ ≤ ∑ _ ∈ P, (numeric n + probes n*pathRate n) := by
        apply sum_le_sum
        intro j h
        obtain ⟨_,x,y,_⟩ := machine_spec G s hk kn past log ⟨j,h⟩
        exact Nat.add_le_add x (Nat.mul_le_mul_right _ y)
      _ ≤ _ := by
        rw [sum_const,smul_eq_mul]
        exact Nat.mul_le_mul_right _ (Fair.card_bound P)
  obtain ⟨eq,h⟩ := contest_spec G past log s hk kn
  simp only [v,native,Program.cache_eq,e]
  exact ⟨eq,Nat.add_le_add h t⟩
end Directed.Serial
