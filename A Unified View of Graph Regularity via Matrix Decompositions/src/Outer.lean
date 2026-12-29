import Ordered
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Algorithmic
open Learn
variable {V : Type} [Fintype V]

def trials (n : ℕ) := n*(n+1)^2+1
def had (A H : Mat V) : Mat V := fun p => A p * H p

variable (A : Mat V) (τ : ℝ) (Q : Mat V → Cut V) (cert : Mat V → V → ℝ)
def reward (r : ℕ) (z : V → ℝ) (i : V) : ℝ :=
  ⌊cert (had A (trial A τ Q z r).F) i / weights z i⌋₊

def passed (r : ℕ) (z : V → ℝ) : Prop :=
  let R := (trial A τ Q z r).R A
  |rect R (Q R)| ≤ 2*τ

def state (r t : ℕ) := play (run (reward A τ Q cert r) t)

theorem state_prob [Nonempty V] (r t : ℕ) : Prob (state A τ Q cert r t) :=
  play_prob (run_nn _ _)

def times (r : ℕ) := (range (trials (Fintype.card V))).filter fun t =>
  passed A τ Q r (state A τ Q cert r t)

def lengths := (Icc 1 (Fintype.card V ^ 2)).filter fun r => (times A τ Q cert r).Nonempty

def search : Output V :=
  let S := lengths A τ Q cert
  if hs : S.Nonempty then
    let r := S.min' hs
    have hr : (times A τ Q cert r).Nonempty := (mem_filter.mp (S.min'_mem hs)).2
    trial A τ Q (state A τ Q cert r ((times A τ Q cert r).min' hr)) r
  else exactList A

theorem first (hs : (lengths A τ Q cert).Nonempty) :
    ∃ r t, r ∈ lengths A τ Q cert ∧ t ∈ times A τ Q cert r ∧
    (∀ i ∈ lengths A τ Q cert, r ≤ i) ∧ (∀ j ∈ times A τ Q cert r, t ≤ j) ∧
    search A τ Q cert = trial A τ Q (state A τ Q cert r t) r := by
  let S := lengths A τ Q cert
  let r := S.min' hs
  have hr : (times A τ Q cert r).Nonempty := (mem_filter.mp (S.min'_mem hs)).2
  let T := times A τ Q cert r
  refine ⟨r,T.min' hr,S.min'_mem hs,T.min'_mem hr,fun i hi => min'_le _ i hi,
    fun j hj => min'_le _ j hj,?_⟩
  simp only [search,dite_eq_left hs]
  rfl

theorem guarantee [Nonempty V] {K : ℝ} (ht : 0 < τ) (hk : 0 ≤ K)
    (hq : Oracle.Guarantee Q K) :
    let D := search A τ Q cert
    (∀ i, 0 < D.e i) ∧ 1 ≤ D.len ∧ D.len ≤ Fintype.card V ^ 2 ∧
    D.Bounded (max τ (norm₁ A)) ∧ (∀ C, |rect (D.R A) C| ≤ K * (2*τ)) ∧
    A = full D.e D.F + D.R A := by
  by_cases hs : (lengths A τ Q cert).Nonempty
  · obtain ⟨r,t,hr,htm,_,_,eq⟩ := first A τ Q cert hs
    rw [eq]
    have hz := state_prob A τ Q cert r t
    have bounds := mem_Icc.mp (mem_filter.mp hr).1
    refine ⟨weights_pos hz,bounds.1,bounds.2,fun i =>
      (trial_mass _ _ _ hz r ht i).trans (le_max_left _ _),fun C => ?_,Output.identity _ A⟩
    exact (hq _ C).trans (mul_le_mul_of_nonneg_left (mem_filter.mp htm).2 hk)
  · simp only [search,dite_eq_right hs]
    have eq : (exactList A).len = Fintype.card V ^ 2 := by simp [exactList,pow_two]
    have lo : 1 ≤ (exactList A).len := by rw [eq]; exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ Fintype.card_pos.ne')
    refine ⟨fun _ => zero_lt_one,lo,eq.le,fun i =>
      (exact_mass A i).trans (le_max_right _ _),fun C => ?_,Output.identity _ A⟩
    rw [exact_R]
    simpa [rect] using (show (0:ℝ) ≤ K * (2*τ) by positivity)

/-- Interface to the existing regret argument. The comparator is absent from search. -/
theorem length_of_gain [Nonempty V] {r : ℕ} (hr : 1 ≤ r) {p : V → ℝ} (hp : Prob p)
    (gain : ∀ z, Prob z → ¬passed A τ Q r z →
      (∀ i, 0 ≤ reward A τ Q cert r z i ∧ reward A τ Q cert r z i ≤ Fintype.card V) ∧
      2 ≤ ev p (reward A τ Q cert r z) - ev z (reward A τ Q cert r z)) :
    (search A τ Q cert).len ≤ r := by
  by_cases small : r ≤ Fintype.card V ^ 2
  · obtain ⟨t,ht,hm⟩ := succeeds (reward A τ Q cert r) (passed A τ Q r) hp
      (W := Fintype.card V + 1) (γ := 1) zero_lt_one
      (by simpa only [add_sub_cancel_right,one_add_one_eq_two] using gain)
      (trials (Fintype.card V)) (by simp [trials])
    have hrm : r ∈ lengths A τ Q cert := mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hr,small⟩,t,mem_filter.mpr ⟨mem_range.mpr ht,hm⟩⟩
    obtain ⟨i,j,_,_,hi,_,he⟩ := first A τ Q cert ⟨r,hrm⟩
    rw [he]; exact hi r hrm
  · by_cases hs : (lengths A τ Q cert).Nonempty
    · obtain ⟨i,j,hi,_,_,_,he⟩ := first A τ Q cert hs
      rw [he]; exact (mem_Icc.mp (mem_filter.mp hi).1).2.trans (le_of_not_ge small)
    · simp only [search,dite_eq_right hs]
      simpa [exactList,pow_two] using le_of_not_ge small

end GraphRegularity.Algorithmic
