import ReachabilityPreservers.Selector
namespace ReachabilityPreservers.Search
open Finset
variable {V : Type*} [LinearOrder V] [Fintype V] [Nonempty V]

def pick (G P X B : Graph V) :=
  if test G X P = true ∧ (test G B P ≠ true ∨ X.card ≤ B.card) then X else B

omit [Nonempty V] in
theorem pick_spec (G P X B : Graph V) (m : ℕ)
    (h : Preserves G X P ∧ X.card ≤ m ∨ Preserves G B P ∧ B.card ≤ m) :
    Preserves G (pick G P X B) P ∧ (pick G P X B).card ≤ m := by
  unfold pick
  split <;> simp only [ne_eq,test_spec] at * <;> grind

def solve (G P A B : Graph V) :=
  let n := Fintype.card V
  let k := tuning n
  pick G P (A ∪ route G P k (2*n/k) (2*bits n)) B

/-- The two output premises apply on disjoint ranges. No optimum, range
bit, approximation constant or slack parameter is supplied to solve. -/
def External (G P A B H : Graph V) (C : ℕ) :=
  let n := Fintype.card V
  let k := tuning n
  (n^5 ≤ H.card^7 → ThinOK G P A k ∧ A.card ≤ C*k*H.card) ∧
  (H.card^7 < n^5 → Preserves G B P ∧ B.card ≤ C*k*H.card)

omit [Nonempty V] in
theorem large (G P H A J : Graph V) (k r L C : ℕ)
    (hk : 0 < k) (hr : r*k ≤ 2*Fintype.card V) (scale : Fintype.card V^4 ≤ k^7)
    (hn : 0 < Fintype.card V)
    (regime : Fintype.card V^5 ≤ H.card^7)
    (a : ThinOK G P A k) (c : A.card ≤ C*k*H.card)
    (j : Preserves G J (thick G P k))
    (size : J.card ≤ 2 * (3 * Fintype.card V + Nat.sqrt (Fintype.card V * (r*L * H.card * (r*L))))) :
    Preserves G (A ∪ J) P ∧ (A ∪ J).card ≤ (C+6+4*L)*k*H.card := by
  refine ⟨⟨union_subset a.1 j.1,fun p hp u => ?_⟩,?_⟩
  · by_cases eq : p.1 = p.2
    · rw [eq]
    rcases lt_or_ge (via G p).card k with l|l
    · exact liftReach subset_union_left (a.2 p hp l u)
    · exact liftReach subset_union_right (j.2 p (mem_filter.mpr ⟨hp,eq,l⟩) u)
  · obtain ⟨t,n⟩ := balance hn scale regime
    have m := size.trans (thick_cost hk hr t n)
    exact (card_union_le _ _).trans ((Nat.add_le_add c m).trans (by apply le_of_eq; ring))

theorem solve_spec (G P A B H : Graph V) (C : ℕ)
    (opt : SteinerOptimal G P H) (service : External G P A B H C) :
    let n := Fintype.card V
    Preserves G (solve G P A B) P ∧
      (solve G P A B).card ≤ (C+6+8*bits n)*tuning n*H.card := by
  let n := Fintype.card V
  have hn : 0 < n := Fintype.card_pos
  let k := tuning n
  obtain ⟨hk,scale,_⟩ := tune hn
  have small : P.card < 2^(2*bits n) := by
    have b := card_le_univ P
    rw [Fintype.card_prod,← sq] at b
    rw [mul_comm,pow_mul]
    exact b.trans_lt (Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
      (by decide))
  let r := 2*n/k
  have hr : 2*n ≤ (r+1)*k := (Nat.lt_div_mul_add hk).le.trans (by rw [add_mul,one_mul])
  apply pick_spec
  rcases lt_or_ge (H.card^7) (n^5) with lt|ge
  · obtain ⟨p,b⟩ := service.2 lt
    exact .inr ⟨p,b.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))⟩
  obtain ⟨a,c⟩ := service.1 ge
  obtain ⟨j,m⟩ := route_spec G P k r (2*bits n) hk hr small
  have q := large G P H A _ k r (2*bits n) C hk (Nat.div_mul_le_self _ _) scale hn
    ge a c j (m H opt.1)
  rw [← mul_assoc 4 2] at q
  exact .inl q

theorem executable_ratio (G P A B H : Graph V) (C d a : ℕ)
    (opt : SteinerOptimal G P H) (service : External G P A B H C)
    (hd : 0 < d) (factor : C^d ≤ a * Fintype.card V) :
    Preserves G (solve G P A B) P ∧
    (solve G P A B).card^(7*d) ≤ coefficient d a * Fintype.card V^(4*d+7) * H.card^(7*d) := by
  obtain ⟨u,v⟩ := solve_spec G P A B H C opt service
  exact ⟨u,absorb Fintype.card_pos hd (tune Fintype.card_pos).2.2 factor v⟩

end ReachabilityPreservers.Search
