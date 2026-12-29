import SubsetFT.DistanceReview
import SubsetFT.Lower
namespace SubsetFT.ExactSpokes
open Scale Review
variable {n M k : Nat} {d : Bool} {s t i a b v : Fin M} {H : Rel M}

/-- Section 5.1, lines 967–978. Label u_j by n-j and w_j by n+j-1.
M is the total number of vertices, instantiated as n+σ. -/
def arc (n : Nat) (a b : Fin M) :=
  a.val < n ∧ ((b.val = a.val+1 ∧ b.val < n) ∨ n ≤ b.val)

def graph (n : Nat) (d : Bool) : Rel M :=
  fun a b => arc n a b ∨ d = false ∧ arc n b a

def weight (n : Nat) (a b : Fin M) :=
  if max a.val b.val < n then 1 else (n - min a.val b.val)*n^4

def price (n : Nat) (i : Fin M) := i.val + (n-i.val)*n^4

theorem formula {j : Nat} (hj : j ≤ n) (hi : i.val = n-j) :
    price n i = j*n^4 + (n-j) := by
  rw [price,hi,show n-(n-j) = j by omega,Nat.add_comm]

theorem structureOf (n M : Nat) (d : Bool) :
    (d = true → Forward (graph (M:=M) n d)) ∧
    (d = false → MetricSymm (graph (M:=M) n d) (weight n)) ∧
    (∀ a : Fin M, ¬graph n d a a) ∧
    ∀ a b : Fin M, graph n d a b → 0 < weight n a b ∧ weight n a b ≤ n^5 := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro rfl x y e
    simp [graph,arc] at e
    omega
  · rintro rfl
    exact ⟨by intro x y e; simp [graph] at *; exact e.symm,
      fun x y => by rw [weight,weight,Nat.max_comm,Nat.min_comm]⟩
  · intro x
    simp [graph,arc]
  · intro x y e
    simp only [graph,arc] at e
    have pos : 0 < n := by omega
    unfold weight
    split
    · exact ⟨Nat.zero_lt_one,Nat.pow_pos pos⟩
    rw [Nat.pow_succ n 4,Nat.mul_comm (n^4)]
    exact ⟨Nat.mul_pos (by omega) (Nat.pow_pos pos),Nat.mul_le_mul_right _ (by omega)⟩

/-- For the paper's i=1 there is no u₀. Demand the intact query.
All other positions delete the successor toward the end of the spine. -/
def failure (n : Nat) (i : Fin M) : Fault M :=
  if h : i.val+1 < n ∧ i.val+1 < M then .vertex ⟨i.val+1,h.2⟩ else .ok

theorem failureAt (hn : n ≤ M) (hi : i.val+1 < n) :
    failure n i = .vertex ⟨i.val+1,by omega⟩ := by simp [failure,hi,show i.val+1 < M by omega]

theorem intact (hi : i.val+1 = n) : failure n i = .ok := by simp [failure,hi]

theorem permitted (i : Fin M) : single d true (failure n i) := by
  unfold failure;split <;> simp [single]

theorem clear (ha : a.val ≤ i.val) (hb : b.val ≤ i.val ∨ n ≤ b.val) :
    live (failure n i) a b := by
  unfold failure
  split <;> simp [live,Fin.ext_iff] <;> omega

theorem blocked (ha : a.val ≤ i.val) (hb : b.val < n)
    (e : cut (graph n d) (failure n i) a b) : b.val ≤ i.val := by
  simp only [cut,graph,arc] at e
  unfold failure at e
  split at e <;> simp [live,Fin.ext_iff] at e <;> omega

/-- Strictly earlier exits exceed the full budget even before
accounting for any other edge. The comparison is vacuous at n=1. -/
theorem early (hi : i.val < n) (ha : a.val < i.val) :
    price n i < (n-a.val)*n^4 := by
  have pow : n ≤ n^4 := by
    simpa using Nat.pow_le_pow_right (show 0 < n by omega) (show 1 ≤ 4 by decide)
  have h := Nat.mul_le_mul_right (n^4) (show n-i.val+1 ≤ n-a.val by omega)
  rw [Nat.succ_mul] at h
  unfold price
  omega

def trail (a b : Fin M) : List (Fin M) :=
  (List.range' (a.val+1) (b.val-a.val)).map fun j => if h : j < M then ⟨j,h⟩ else b

theorem next (h : b.val = a.val+1) (le : b.val ≤ v.val) :
    trail a v = b::trail b v := by
  unfold trail
  rw [show v.val-a.val = (v.val-b.val)+1 by omega,List.range'_succ,List.map_cons,← h,
    dite_eq_left b.isLt]

end SubsetFT.ExactSpokes
