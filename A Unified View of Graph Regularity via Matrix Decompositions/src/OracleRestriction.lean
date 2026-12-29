import RationalPath
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Algorithmic.Arithmetic
open Learn Quad Oracle
variable {V : Type} [Fintype V] [Nonempty V] {A : Mat V} {τ : ℝ}
variable {Q Q' : Mat V → Cut V} {z : V → ℝ} {κ : ℕ}

def Agree (Q Q' : Mat V → Cut V) := ∀ M, RatVec M → Q M = Q' M
def RationalGuarantee (Q : Mat V → Cut V) (κ : ℕ) :=
  ∀ M, RatVec M → ∀ C, |rect M C| ≤ κ * |rect M (Q M)|

omit [Nonempty V] in
theorem extend (hk : 0 < κ) (hq : RationalGuarantee Q κ) :
    ∃ Q', Agree Q Q' ∧ Guarantee Q' κ := by
  choose best _ good using fun M : Mat V => exists_max_image univ
    (fun C => |rect M C|) univ_nonempty
  refine ⟨fun M => if RatVec M then Q M else best M,fun M h => by simp [h],fun M C => ?_⟩
  dsimp only
  split
  · exact hq M (by assumption) C
  · exact (good M C (mem_univ C)).trans
      (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hk))

def Valid (D : Output V) := RatVec D.e ∧ RatVec D.coef

omit [Fintype V] [Nonempty V] in
theorem sums {D : Output V} (h : Valid D) : RatVec D.F := by
  intro p
  apply R.sum_mem
  intro i _
  split
  · exact h.2 i
  · exact R.zero_mem

omit [Fintype V] [Nonempty V] in
theorem residual {D : Output V} (ha : RatVec A) (h : Valid D) : RatVec (D.R A) :=
  fun p => R.sub_mem (ha p) (R.mul_mem (R.mul_mem (h.1 _) (h.1 _)) (sums h p))

theorem trials_eq (ha : RatVec A) (ht : τ ∈ R) (hz : RatVec z) (hp : Prob z)
    (eq : Agree Q Q') (r : ℕ) :
    Valid (trial A τ Q z r) ∧ trial A τ Q z r = trial A τ Q' z r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    have one (i : ℕ) (hi : i < r) :
        coeff A (weights z) τ Q i ∈ R ∧
        chosen A (weights z) τ Q i = chosen A (weights z) τ Q' i ∧
        coeff A (weights z) τ Q i = coeff A (weights z) τ Q' i := by
      obtain ⟨ok,g⟩ := ih i hi
      have same := eq _ (residual ha ok)
      rw [(trial_step A τ Q hp i).2,(trial_step A τ Q hp i).1,
        (trial_step A τ Q' hp i).1,(trial_step A τ Q' hp i).2,← g,same]
      refine ⟨?_,rfl,rfl⟩
      split
      · exact R.zero_mem
      · apply R.div_mem _ (by simp)
        split
        · exact ht
        · exact R.neg_mem ht
    refine ⟨⟨rweights hz,fun i => (one _ i.isLt).1⟩,?_⟩
    unfold trial
    congr 1
    · exact funext fun i => (one _ i.isLt).2.1
    · exact funext fun i => (one _ i.isLt).2.2

theorem run_congr (a b : (V → ℝ) → V → ℝ) (t : ℕ) (ha : ∀ z, RatVec (a z))
    (ab : ∀ p, RatVec p → Prob p → a p = b p) : run a t = run b t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_step,run_step,← ih,ab _ (plays (scores a ha t)) (play_prob (run_nn a t))]

theorem states_eq (ha : RatVec A) (ht : τ ∈ R) (eq : Agree Q Q') (r t : ℕ) :
    state A τ Q (certificate Q κ) r t = state A τ Q' (certificate Q' κ) r t := by
  unfold state
  apply congrArg play
  refine run_congr _ _ t (fun _ _ => rc _) ?_
  intro p rat hp
  obtain ⟨ok,same⟩ := trials_eq ha ht rat hp eq r
  have h : RatVec (had A (trial A τ Q p r).F) := fun i => R.mul_mem (ha i) (sums ok i)
  funext i
  unfold Algorithmic.reward certificate
  rw [← same,eq _ h]

theorem invariant (ha : RatVec A) (ht : τ ∈ R) (eq : Agree Q Q') :
    decompose Q κ A τ = decompose Q' κ A τ := by
  have te (r) : times A τ Q (certificate Q κ) r = times A τ Q' (certificate Q' κ) r := by
    ext t
    obtain ⟨ok,same⟩ := trials_eq ha ht (outer A τ Q (certificate Q κ) r t)
      (state_prob A τ Q (certificate Q κ) r t) eq r
    simp only [times,mem_filter]
    dsimp only [passed]
    rw [← states_eq (κ := κ) ha ht eq,← same,eq _ (residual ha ok)]
  have leq : lengths A τ Q (certificate Q κ) = lengths A τ Q' (certificate Q' κ) := by
    ext r; simp only [lengths,mem_filter,te]
  by_cases hs : (lengths A τ Q (certificate Q κ)).Nonempty
  · obtain ⟨r,t,hr,hm,lo,lt,out⟩ := first A τ Q (certificate Q κ) hs
    obtain ⟨i,j,hi,hj,li,lj,out'⟩ := first A τ Q' (certificate Q' κ) (leq ▸ hs)
    rw [← leq] at hi li
    have ir := le_antisymm (li r hr) (lo i hi)
    subst i
    rw [← te] at hj lj
    have jt := le_antisymm (lj t hm) (lt j hj)
    subst j
    unfold decompose
    rw [out,out',← states_eq (κ := κ) ha ht eq]
    exact (trials_eq ha ht (outer A τ Q (certificate Q κ) r t) (state_prob A τ Q (certificate Q κ) r t) eq r).2
  · have hs' : ¬ (lengths A τ Q' (certificate Q' κ)).Nonempty := leq ▸ hs
    simp only [decompose,search,dite_eq_right hs,dite_eq_right hs']

theorem rational_output (ha : RatVec A) (ht : τ ∈ R) :
    Valid (decompose Q κ A τ) ∧ RatVec (decompose Q κ A τ).F ∧ RatVec ((decompose Q κ A τ).R A) := by
  suffices h : Valid (decompose Q κ A τ) from ⟨h,sums h,residual ha h⟩
  unfold decompose
  by_cases hs : (lengths A τ Q (certificate Q κ)).Nonempty
  · obtain ⟨r,t,_,_,_,_,h⟩ := first A τ Q (certificate Q κ) hs
    rw [h]
    exact (trials_eq ha ht (outer A τ Q (certificate Q κ) r t) (state_prob A τ Q (certificate Q κ) r t)
      (Q' := Q) (fun _ _ => rfl) r).1
  · simp only [search,dite_eq_right hs]
    exact ⟨fun _ => R.one_mem,fun i => ha (index V i)⟩

end GraphRegularity.Algorithmic.Arithmetic
