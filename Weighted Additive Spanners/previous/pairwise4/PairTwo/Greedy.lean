import PairTwo.Residual
open Finset
namespace WA.Exec.Pair
variable {V : Type} [LinearOrder V] [Fintype V] {N : Network V} {P : Finset (V × V)} {q : ℕ}
local notation "n" => Fintype.card V

def hits (T : V × V → Finset V) (P : Finset (V × V)) (x : V) :=
  P.filter fun p => x ∈ T p

/-- Threshold cover with an explicit parameter for the original demand count. -/
def cover (T : V × V → Finset V) (a b : ℕ) : List V → Finset (V × V) → Finset V
  | [], _ => ∅
  | x::xs, P =>
    let Q := hits T P x
    if b < a*#Q then insert x (cover T a b xs (P \ Q))
    else cover T a b xs P

omit [Fintype V] in
theorem cover_spec (T : V × V → Finset V) (a b : ℕ) (xs : List V) (P : Finset (V × V)) :
    let R := cover T a b xs P
    b*#R ≤ a*#P ∧ ∀ U ⊆ P, (∀ p ∈ U, Disjoint R (T p)) →
      ∀ x ∈ xs, a*#(hits T U x) ≤ b := by
  induction xs generalizing P with
  | nil => simp [cover]
  | cons x xs ih =>
    let Q := hits T P x
    by_cases h : b < a*#Q
    · let R := cover T a b xs (P \ Q)
      rw [show cover T a b (x::xs) P = insert x R by rw [cover]; exact ite_eq_left h]
      obtain ⟨le,left⟩ := ih (P \ Q)
      refine ⟨?_,?_⟩
      · apply (Nat.mul_le_mul_left b (card_insert_le x R)).trans
        rw [mul_add,mul_one]
        have eq := congrArg (a * ·) (card_sdiff_add_card_eq_card (show Q ⊆ P from filter_subset ..))
        rw [mul_add] at eq
        change b*#R ≤ _ at le
        omega
      intro U sub dis z hz
      have miss : ∀ p ∈ U, x ∉ T p := fun p hp => disjoint_left.mp (dis p hp) (mem_insert_self ..)
      rcases List.mem_cons.mp hz with rfl|hz
      · have empty : hits T U z = ∅ := by
          ext p
          simp [hits]
          exact miss p
        simp [empty]
      exact left U (fun p hp => mem_sdiff.mpr ⟨sub hp,fun e => miss p hp (mem_filter.mp e).2⟩)
        (fun p hp => disjoint_left.mpr (fun _ ht => disjoint_left.mp (dis p hp) (mem_insert_of_mem ht))) z hz
    rw [show cover T a b (x::xs) P = cover T a b xs P by rw [cover]; exact ite_eq_right h]
    obtain ⟨le,left⟩ := ih P
    refine ⟨le,?_⟩
    intro U sub dis z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact (Nat.mul_le_mul_left a (card_le_card (filter_subset_filter _ sub))).trans
        (Nat.le_of_not_gt h)
    exact left U sub dis z hz

def roots (N : Network V) (P : Finset (V × V)) (q : ℕ) :=
  cover (targets N q) (1536*q) #P (vertices V) P

def fallback (N : Network V) (P : Finset (V × V)) (q : ℕ) :=
  trial N P q (roots N P q)

theorem fallback_spec (N : Network V) (hn : 0 < n) (pos : 0 < #P) (hq : 0 < q) (hp : #P ≤ q^3) :
    let H := fallback N P q
    H ⊆ N.E ∧ #H ≤ 1538*n*q ∧ 512*#(remaining N P H) ≤ #P := by
  let T := targets N q
  let R := roots N P q
  let U := remaining N P (fallback N P q)
  obtain ⟨bound,left⟩ := cover_spec T (1536*q) #P (vertices V) P
  rw [mul_comm #P] at bound
  have size : #R ≤ 1536*q := Nat.le_of_mul_le_mul_right bound pos
  obtain ⟨sb,cb,_⟩ := base_spec N hp
  obtain ⟨st,ct,_⟩ := Two.forest_spec N R
  refine ⟨union_subset sb st,?_,?_⟩
  · apply (card_union_le ..).trans
    exact (Nat.add_le_add cb (ct.trans (Nat.mul_le_mul_right _ size))).trans (by apply le_of_eq; ring)
  have spec (p) (h : p ∈ U) := missed (N := N) (R := R) hq hp h
  have le : ∀ x, 1536*q*#(hits T U x) ≤ #P :=
    fun x => left U (fun p h => (spec p h).1) (fun p h => (spec p h).2.2) x (by simp [vertices])
  have eq : ∑ p ∈ U, #(T p) = ∑ x : V, #(hits T U x) := by
    calc
      _ = ∑ p ∈ U, ∑ x : V, if x ∈ T p then 1 else 0 := by
        apply sum_congr rfl
        intro p _
        rw [← sum_filter]
        simp
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro x _
        rw [← sum_filter]
        simp [hits]
  change 512*#U ≤ #P
  apply Nat.le_of_mul_le_mul_left _ hn
  calc
    _ = 512 * ∑ _p ∈ U, n := by simp; ring
    _ ≤ 512 * ∑ p ∈ U, 3*q*#(T p) := Nat.mul_le_mul_left _
      (sum_le_sum fun p h => (spec p h).2.1)
    _ = ∑ x : V, 1536*q*#(hits T U x) := by rw [← mul_sum,eq,← mul_sum]; ring
    _ ≤ n*#P := by simpa using sum_le_sum (s := (univ : Finset V)) (fun x _ => le x)

end WA.Exec.Pair
