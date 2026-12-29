import HistoryGain
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Algorithmic.Quad
open Learn
variable {V : Type} [Fintype V]

/-- The cited real vector estimate [4], in terms of the normalized columns of a history.
The squared norms of both columns for each vertex sum to at most β. -/
def VectorEstimate (M : Mat V) :=
  ∀ (T : ℕ) (v : ℕ → X V) (β G : ℝ), (∀ t < T, 0 < mass (sq (v t))) →
    (∀ i, (∑ t ∈ range T, dist (v t) i) ≤ β) →
    (∀ C, |rect M C| ≤ G) →
    (∑ t ∈ range T, cross M (v t) / mass (sq (v t))) ≤ 8 * G * β

theorem succeeds_inner [Nonempty V] {M : Mat V} (vec : VectorEstimate M)
    {P : ℝ} (hp : 0 < P) {j : ℕ} (_hj : 0 < j)
    (boundM : ∀ C, |rect M C| ≤ (j:ℝ)/8 * P) : (good M P j).Nonempty := by
  let T := rounds V j
  let N : ℝ := bound V j
  let a := pay M P j
  let z := history M P j
  have hn : (0:ℝ) < Fintype.card V := by positivity
  have ht : (Fintype.card V:ℝ) * (N+1)^2 < T := by simp [T,N,rounds]
  have tp : (0:ℝ) < T := lt_of_le_of_lt (by positivity) ht
  by_contra h
  have fail (t : ℕ) (ht : t < T) : check M P j (z t) ≠ none :=
    fun he => h ⟨t,mem_filter.mpr ⟨mem_range.mpr ht,he⟩⟩
  let v (t : ℕ) := (check M P j (z t)).getD 0
  have somev (t : ℕ) (hlt : t < T) : check M P j (z t) = some (v t) := by
    unfold v
    cases he : check M P j (z t)
    · exact False.elim (fail t hlt he)
    · rfl
  let f := fun t => dist (v t)
  have prob (t : ℕ) (hlt : t < T) : Prob (f t) := (failure (somev t hlt)).2.1
  have eq (t : ℕ) (hlt : t < T) (i : V) : a (play (run a t)) i = (⌊N*f t i⌋₊:ℝ) := by
    change pay M P j (z t) i = _
    rw [pay,somev t hlt]
  let b := fun i => ∑ t ∈ range T, f t i
  obtain ⟨i,_,maxi⟩ := exists_max_image univ b univ_nonempty
  have up := vec T v (b i) _ (fun t hlt => (failure (somev t hlt)).1)
    (fun k => maxi k (mem_univ k)) boundM
  have lo := sum_lt_sum_of_nonempty (show (range T).Nonempty from ⟨0,mem_range.mpr (Nat.cast_pos.mp tp)⟩)
    (fun t hm => (failure (somev t (mem_range.mp hm))).2.2)
  have r := lo.trans_le up
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul] at r
  let E := ∑ t ∈ range T, ev (z t) (f t)
  have ineq : (j:ℝ)*E + T * (1/(Fintype.card V:ℝ)) < j * b i := by
    apply lt_of_mul_lt_mul_left _ hp.le
    apply r.trans_eq
    ring
  have gap := mul_lt_mul_of_pos_left ineq hn
  rw [mul_add, mul_left_comm (Fintype.card V:ℝ) (T:ℝ),mul_one_div,div_self hn.ne',mul_one] at gap
  have c : N * (b i - E) ≤ 3*T := cumulative a f (by unfold N; positivity) T ht prob eq i
  have ne : N = 4 * (Fintype.card V:ℝ) * j := by simp [N,bound]
  rw [ne] at c
  linarith only [gap,c,tp]

theorem selected [Nonempty V] {M : Mat V} (vec : VectorEstimate M)
    {Q : Mat V → Cut V} {κ : ℕ} (hk : 0 < κ) (hq : Oracle.Guarantee Q κ)
    (hp : 0 < |rect M (Q M)|) :
    ∀ x, cross M x ≤ |rect M (Q M)| * ((8*κ:ℝ)+1) *
      ∑ i, certificate Q κ M i * sq x i := by
  let P := |rect M (Q M)|
  let j := 8*κ
  have ok := succeeds_inner vec hp (show 0 < j by unfold j; omega) (by
    intro C
    simpa [j] using hq M C)
  let t := (good M P j).min' ok
  let z := history M P j t
  have he : check M P j z = none := (mem_filter.mp ((good M P j).min'_mem ok)).2
  have hc : certificate Q κ M = blend j z := by
    unfold certificate choose
    rw [ite_eq_right hp.ne',dite_eq_left ok]
  have q := Pivot.Form.witness_correct (form M (scaled P j z))
  unfold check at he
  rw [he] at q
  intro x
  have hh := q x
  rw [form_eq,sub_nonneg] at hh
  refine hh.trans_eq ?_
  rw [hc,mul_sum]
  apply sum_congr rfl
  intro i _
  have jn : (j:ℝ) = 8 * κ := by simp [j]
  unfold scaled blend
  rw [jn]
  unfold P
  field_simp

end GraphRegularity.Algorithmic.Quad
