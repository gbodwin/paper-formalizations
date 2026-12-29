import RuleCore
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Rule
open Algorithmic Learn Algorithmic.Quad
variable {V : Type} [Fintype V] (rule : Rule V)
variable {M : Mat V} {P : ℝ} {j : ℕ} {p : V → ℝ} {x : X V}
theorem failure (h : check rule M P j p = some x) :
    0 < mass (Quad.sq x) ∧ Prob (Quad.dist x) ∧
    P*(j*ev p (Quad.dist x) + 1/(Fintype.card V:ℝ)) < cross M x / mass (Quad.sq x) := by
  have bad := rule.sound M (Quad.scaled P j p)
  unfold check at h
  rw [h] at bad
  change (form M (Quad.scaled P j p)).q x < 0 at bad
  rw [form_eq,sub_neg] at bad
  have sn (i) : 0 ≤ Quad.sq x i := by unfold Quad.sq; positivity
  have pos : 0 < mass (Quad.sq x) := by
    by_contra! h0
    have z := (sum_nonneg (s := univ) (fun i _ => sn i)).antisymm h0
    have ez (i) := (sum_eq_zero_iff_of_nonneg (fun i _ => sn i)).mp z.symm i (mem_univ i)
    have ex : x = 0 := by
      funext ⟨b,i⟩
      have he := ez i
      unfold Quad.sq at he
      cases b <;> simp only [Pi.zero_apply] <;>
        nlinarith [sq_nonneg (x (true,i)),sq_nonneg (x (false,i))]
    subst x; simp [Quad.sq,cross] at bad
  refine ⟨pos,norm_prob sn pos,?_⟩
  apply lt_of_eq_of_lt _ ((div_lt_div_iff_of_pos_right pos).mpr bad)
  unfold Quad.scaled unif ev
  simp only [mul_add,add_mul,sum_add_distrib,← mul_sum,mul_assoc]
  simp only [Quad.dist,← mul_div_assoc,← sum_div]
  change _ = (_ + _ * (_ * mass (Quad.sq x))) / _
  field_simp
theorem succeeds_inner [Nonempty V] {M : Mat V} (vec : VectorEstimate M)
    {P : ℝ} (hp : 0 < P) {j : ℕ} (_hj : 0 < j)
    (boundM : ∀ C, |rect M C| ≤ (j:ℝ)/8 * P) : (good rule M P j).Nonempty := by
  let T := Quad.rounds V j
  let N : ℝ := bound V j
  let a := pay rule M P j
  let z := history rule M P j
  have hn : (0:ℝ) < Fintype.card V := by positivity
  have ht : (Fintype.card V:ℝ) * (N+1)^2 < T := by simp [T,N,Quad.rounds]
  have tp : (0:ℝ) < T := lt_of_le_of_lt (by positivity) ht
  by_contra h
  have fail (t : ℕ) (ht : t < T) : check rule M P j (z t) ≠ none :=
    fun he => h ⟨t,mem_filter.mpr ⟨mem_range.mpr ht,he⟩⟩
  let v (t : ℕ) := (check rule M P j (z t)).getD 0
  have somev (t : ℕ) (hlt : t < T) : check rule M P j (z t) = some (v t) := by
    unfold v
    cases he : check rule M P j (z t)
    · exact False.elim (fail t hlt he)
    · rfl
  let f := fun t => Quad.dist (v t)
  have prob (t : ℕ) (hlt : t < T) : Prob (f t) := (failure rule (somev t hlt)).2.1
  have eq (t : ℕ) (hlt : t < T) (i : V) : a (play (run a t)) i = (⌊N*f t i⌋₊:ℝ) := by
    change pay rule M P j (z t) i = _
    rw [pay,somev t hlt]
  let b := fun i => ∑ t ∈ range T, f t i
  obtain ⟨i,_,maxi⟩ := exists_max_image univ b univ_nonempty
  have up := vec T v (b i) _ (fun t hlt => (failure rule (somev t hlt)).1)
    (fun k => maxi k (mem_univ k)) boundM
  have lo := sum_lt_sum_of_nonempty (show (range T).Nonempty from ⟨0,mem_range.mpr (Nat.cast_pos.mp tp)⟩)
    (fun t hm => (failure rule (somev t (mem_range.mp hm))).2.2)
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
      ∑ i, certificate rule Q κ M i * Quad.sq x i := by
  let P := |rect M (Q M)|
  let j := 8*κ
  have ok := succeeds_inner rule vec hp (show 0 < j by unfold j; omega) (by
    intro C
    simpa [j] using hq M C)
  let t := (good rule M P j).min' ok
  let z := history rule M P j t
  have he : check rule M P j z = none := (mem_filter.mp ((good rule M P j).min'_mem ok)).2
  have hc : certificate rule Q κ M = blend j z := by
    unfold certificate choose
    rw [ite_eq_right hp.ne',dite_eq_left ok]
  have q := rule.sound M (Quad.scaled P j z)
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
  unfold Quad.scaled blend
  rw [jn]
  unfold P
  field_simp

end GraphRegularity.Rule
