import OnlineReachabilityPreservers.SummitFull

/-! Choosing a reserve by maximizing the covered degree, capped at T, with a penalty for the total length reserved. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Citrine
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}
open scoped Classical
noncomputable def near (rows : Fin p → List (Fin n)) (C : Finset (Fin p)) (y : Fin n) :=
  C.filter fun j => y ∈ rows j

noncomputable def score (rows : Fin p → List (Fin n)) (C : Finset (Fin p)) (T : ℕ) :=
  ∑ y, min T (near rows C y).card

noncomputable def poor (rows : Fin p → List (Fin n)) (C : Finset (Fin p)) (T : ℕ) (i : Fin p) :=
  (rows i).toFinset.filter fun y => (near rows C y).card < T

variable {C : Finset (Fin p)} {T : ℕ}

theorem gain (fresh : i ∉ C) :
    score rows C T + (poor rows C T i).card ≤ score rows (insert i C) T := by
  have eq : poor rows C T i =
      univ.filter fun y => y ∈ rows i ∧ (near rows C y).card < T := by
    ext; simp [poor]
  unfold score
  rw [eq,card_filter,← sum_add_distrib]
  apply sum_le_sum
  intro y _
  by_cases hit : y ∈ rows i
  · have same : near rows (insert i C) y = insert i (near rows C y) := by
      ext j
      by_cases e : j = i <;> simp [near,e,hit]
    rw [same,card_insert_of_notMem (show i ∉ near rows C y by simp [near,fresh])]
    split <;> omega
  have same : near rows (insert i C) y = near rows C y := by
    ext j
    by_cases e : j = i <;> simp [near,e,hit]
  simp [same,hit]

theorem reserve (rows : Fin p → List (Fin n)) (T : ℕ) :
    ∃ C : Finset (Fin p), (∑ j ∈ C, (rows j).length) ≤ 64*(n*T) ∧
      ∀ i ∉ C, 64*(poor rows C T i).card ≤ (rows i).length := by
  let wt (j : Fin p) := (rows j).length
  let size (C : Finset (Fin p)) := ∑ j ∈ C, wt j
  let val (C : Finset (Fin p)) := 64 * score rows C T + (size univ - size C)
  obtain ⟨C,_,best⟩ := exists_max_image univ val univ_nonempty
  have le (A) : size A ≤ size univ :=
    sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun _ _ _ => Nat.zero_le _)
  refine ⟨C,?_,fun i off => ?_⟩
  · have base := best ∅ (mem_univ _)
    have nil : size ∅ = 0 := by simp [size]
    have cap : score rows C T ≤ n*T := by
      simpa [score] using sum_le_sum (s := univ) fun y _ => min_le_left T (near rows C y).card
    change size C ≤ _
    unfold val at base
    have := le C
    omega
  have test := best (insert i C) (mem_univ _)
  have more : size (insert i C) = (rows i).length + size C := sum_insert off
  have bound := gain (rows := rows) (T := T) off
  have := le C
  unfold val at test
  omega

end OnlineReachabilityPreservers.Detour.Citrine
