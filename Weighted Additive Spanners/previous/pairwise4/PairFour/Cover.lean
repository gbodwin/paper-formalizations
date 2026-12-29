import PairFour.Benefits
open Finset
namespace WA.Exec.Demand
variable {V : Type} [LinearOrder V] [Fintype V]
local notation "n" => Fintype.card V

/-- Repeat a cheap scan on eligible targets still unhit. Each pass
divides the residual bound by four while adding at most 4a roots. -/
def scan (a : ℕ) (T : V × V → Finset V) :
    ℕ → Finset (V × V) → Finset V
  | 0, _ => ∅
  | k+1, P =>
    if P.card = 0 then ∅ else
      Four.choose P a 4 T ∪ scan a T k (Four.missed P a 4 T)

def misses (P : Finset (V × V)) (a : ℕ) (T : V × V → Finset V) (k : ℕ) :=
  P.filter fun p => n ≤ a*#(T p) ∧ Disjoint (scan a T k P) (T p)

theorem scan_spec (hn : 0 < n) (a : ℕ) (T : V × V → Finset V)
    (k : ℕ) (P : Finset (V × V)) :
    #(scan a T k P) ≤ k*(4*a) ∧ 4^k*#(misses P a T k) ≤ #P := by
  induction k generalizing P with
  | zero =>
    refine ⟨by simp [scan],?_⟩
    simpa using card_le_card (show misses P a T 0 ⊆ P from filter_subset ..)
  | succ k ih =>
    by_cases emp : #P = 0
    · have eq := card_eq_zero.mp emp
      simp [eq,scan,misses]
    let Q := Four.missed P a 4 T
    obtain ⟨size,red⟩ := Four.choose_spec hn (Nat.pos_of_ne_zero emp) a 4 T
    obtain ⟨later,left⟩ := ih Q
    have e : scan a T (k+1) P = Four.choose P a 4 T ∪ scan a T k Q :=
      by rw [scan,ite_eq_right emp]
    constructor
    · rw [e]
      exact (card_union_le ..).trans ((Nat.add_le_add size later).trans (by apply le_of_eq; ring))
    have inc : misses P a T (k+1) ⊆ misses Q a T k := by
      intro p m
      obtain ⟨mem,sz,dj⟩ := mem_filter.mp m
      rw [e] at dj
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem,sz,dj.mono_left subset_union_left⟩,
        sz,dj.mono_left subset_union_right⟩
    rw [pow_succ',mul_assoc]
    exact (Nat.mul_le_mul_left 4 ((Nat.mul_le_mul_left _ (card_le_card inc)).trans left)).trans red

end WA.Exec.Demand
