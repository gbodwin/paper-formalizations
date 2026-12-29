import AllTwo.Stars
open Finset
namespace WA.Exec.Two
variable {V : Type} [LinearOrder V] [Fintype V] {N : Network V}
local notation "n" => Fintype.card V

def hitBy (N : Network V) (P : Finset V) (r : V) :=
  P.filter fun x => r ∈ adj N x

/-- Scan candidate roots once. A root is taken only if it hits more than
d of the still uncovered neighborhoods. -/
def chooseRoots (N : Network V) (d : ℕ) : List V → Finset V → Finset V
  | [], _ => ∅
  | r::rs, P =>
    let Q := hitBy N P r
    if d < #Q then insert r (chooseRoots N d rs (P \ Q))
    else chooseRoots N d rs P

theorem choose_spec (N : Network V) (d : ℕ) (rs : List V) (P : Finset V) :
    let R := chooseRoots N d rs P
    d*#R ≤ #P ∧ ∀ r ∈ rs, #(hitBy N (uncovered N P R) r) ≤ d := by
  induction rs generalizing P with
  | nil => simp [chooseRoots]
  | cons r rs ih =>
    let Q := hitBy N P r
    by_cases h : d < #Q
    · let R := chooseRoots N d rs (P \ Q)
      have eq : chooseRoots N d (r::rs) P = insert r R := by
        rw [chooseRoots]
        exact ite_eq_left h
      have sub : uncovered N P (insert r R) ⊆ uncovered N (P \ Q) R := by
        intro x hx
        obtain ⟨hp,hd⟩ := mem_filter.mp hx
        have miss : r ∉ adj N x := disjoint_left.mp hd (mem_insert_self ..)
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hp,fun hq => miss (mem_filter.mp hq).2⟩,
          disjoint_left.mpr (fun _ ht => disjoint_left.mp hd (mem_insert_of_mem ht))⟩
      obtain ⟨bound,left⟩ := ih (P \ Q)
      rw [eq]
      refine ⟨?_,?_⟩
      · apply (Nat.mul_le_mul_left d (card_insert_le r R)).trans
        rw [mul_add,mul_one]
        have := card_sdiff_add_card_eq_card (show Q ⊆ P from filter_subset ..)
        change d*#R ≤ _ at bound
        omega
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · have empty : hitBy N (uncovered N P (insert z R)) z = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro x hx
          obtain ⟨hu,ha⟩ := mem_filter.mp hx
          exact disjoint_left.mp (mem_filter.mp hu).2 (mem_insert_self ..) ha
        rw [empty,card_empty]
        exact Nat.zero_le _
      exact (card_le_card (filter_subset_filter (fun x => z ∈ adj N x) sub)).trans (left z hz)
    · rw [show chooseRoots N d (r::rs) P = chooseRoots N d rs P by
        rw [chooseRoots]; exact ite_eq_right h]
      obtain ⟨bound,left⟩ := ih P
      refine ⟨bound,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · apply le_trans _ (Nat.le_of_not_gt h)
        exact card_le_card (filter_subset_filter _ (filter_subset ..))
      exact left z hz

def roots (N : Network V) := chooseRoots N (degree n) (vertices V) univ

theorem roots_spec (N : Network V) :
    #(roots N) ≤ degree n ∧ #(stars N (roots N)) ≤ n * degree n := by
  let U := uncovered N univ (roots N)
  obtain ⟨bound,left⟩ := choose_spec N (degree n) (vertices V) univ
  rw [card_univ] at bound
  constructor
  · by_cases h : 0 < degree n
    · exact Nat.le_of_mul_le_mul_left (bound.trans ((degree_bounds n).1.trans (sq _).le)) h
    have le := (degree_bounds n).1
    have := card_le_univ (roots N)
    rw [show degree n = 0 by omega] at le
    simp at le
    omega
  have eq : ∑ x ∈ U, #(adj N x) = ∑ r : V, #(hitBy N U r) := by
    calc
      _ = ∑ x ∈ U, ∑ r : V, if r ∈ adj N x then 1 else 0 := by
        apply sum_congr rfl
        intro x _
        rw [← sum_filter]
        simp
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro r _
        rw [← sum_filter]
        simp [hitBy]
  have sz : #(stars N (roots N)) ≤ ∑ x ∈ U, #(adj N x) :=
    card_biUnion_le.trans (sum_le_sum (fun _ _ => card_image_le))
  apply sz.trans
  rw [eq]
  simpa [U,roots] using sum_le_sum (s := (univ : Finset V))
    (fun r _ => left r (by simp [vertices]))

theorem greedy_size (N : Network V) : #(trial N (roots N)) ≤ limit V := by
  obtain ⟨small,sz⟩ := roots_spec N
  have t := (forest_spec N (roots N)).2.1.trans (Nat.mul_le_mul_right n small)
  exact (card_union_le ..).trans ((Nat.add_le_add sz t).trans (by unfold limit; apply le_of_eq; ring))

end WA.Exec.Two
