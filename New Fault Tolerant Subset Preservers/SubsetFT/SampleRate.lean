import SubsetFT.ChosenPairs
namespace SubsetFT.Uniform
open Rect
variable {n L m a p : Nat}

/-- Cap the fixed-size sample at the full vertex set. -/
def sampleSize (n a L : Nat) := min n (2*rounds n a*(n/L+1))

theorem fit (hl : 0 < L) :
    let m := sampleSize n a L
    m = n ∨ ∃ r, n ≤ r*m ∧ rounds n a*r ≤ L := by
  intro m
  by_cases h : m = n
  · exact .inl h
  have e : m = 2*rounds n a*(n/L+1) := by unfold m sampleSize at *;omega
  have hm : 0 < m := by
    rw [e]
    exact Nat.mul_pos (Nat.mul_pos (by decide) (by unfold rounds depth;omega)) (Nat.succ_pos _)
  have le : m ≤ n := Nat.min_le_left _ _
  refine .inr ⟨n/m+1,enough hm,?_⟩
  have sm : (n/m+1)*m ≤ 2*n := by
    have := Nat.mul_div_le n m
    rw [Nat.succ_mul,Nat.mul_comm (n/m)]; omega
  apply Nat.le_of_mul_le_mul_right _ hm
  calc
    rounds n a*(n/m+1)*m = rounds n a*((n/m+1)*m) := Nat.mul_assoc _ _ _
    _ ≤ rounds n a*(2*n) := Nat.mul_le_mul_left _ sm
    _ = 2*rounds n a*n := by ac_rfl
    _ ≤ 2*rounds n a*((n/L+1)*L) := Nat.mul_le_mul_left _ (enough hl)
    _ = L*m := by rw [e]; ac_rfl

def cost (dir : Bool) (n a : Nat) := 10 + 4*rounds n a*(2*price dir n+2)
def limit (dir : Bool) (n a p : Nat) := (2*cost dir n a)^3 * n^4 * p

theorem charge {r : Nat} {dir : Bool} (pos : 0 < L) (le : L ≤ n)
    (lim : p*L^3 ≤ n*n) (low : n*n ≤ p*(2*L)^3)
    (lr : r = sampleSize n a L)
    (len : m ≤ p*extra L + n*r*(2*price dir n+2)) :
    m^3 ≤ limit dir n a p := by
  apply cube pos _ low
  have k : (n/L+1)*L ≤ 2*n := by
    have := Nat.mul_div_le n L
    rw [Nat.succ_mul,Nat.mul_comm (n/L)]; omega
  have rl : r*L ≤ 2*rounds n a*(2*n) := by
    rw [lr]
    apply Nat.le_trans (Nat.mul_le_mul_right L (Nat.min_le_right n (2*rounds n a*(n/L+1))))
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ k
  apply Nat.le_trans (Nat.mul_le_mul_right L len)
  rw [Nat.add_mul,cost,Nat.add_mul]
  apply Nat.add_le_add (end_cost pos lim)
  calc
    n*r*(2*price dir n+2)*L = (n*(2*price dir n+2))*(r*L) := by ac_rfl
    _ ≤ (n*(2*price dir n+2))*(2*rounds n a*(2*n)) := Nat.mul_le_mul_left _ rl
    _ = 4*rounds n a*(2*price dir n+2)*(n*n) := by rw [show 4 = 2*2 by rfl];ac_rfl

theorem someGood {K : Nat} {P : Hit.V n → Prop}
    (h : Likely n m K P) (hk : 1 < K) : ∃ R, R ∈ draws (List.finRange n) m ∧ P R := by
  obtain ⟨le,E,lim,good⟩ := h
  apply Classical.byContradiction
  intro no
  have sub : draws (List.finRange n) m ⊆ E := by
    intro R e
    exact Classical.byContradiction (fun z => no ⟨R,e,good R e z⟩)
  have len := (distinct (List.nodup_finRange n) m).length_le_of_subset sub
  rw [total,List.length_finRange] at len
  have := Nat.le_trans (Nat.mul_le_mul_right _ hk) lim
  have := positive le
  omega
end SubsetFT.Uniform
