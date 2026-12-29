import CalibrationLiteral
import CalibrationOrdered

noncomputable section
open scoped Classical
namespace GraphRegularity.Calibration
open GraphRegularity.Uniform Algorithmic.Arithmetic
variable {V : Type} [Fintype V] {G : Graph V} {α η a C ε : ℝ}
  {Q Q' : Mat V → Cut V}

theorem tolerance_rat (hg : RatVec G.adj) (ea : ε ∈ R) (aa : a ∈ R) (ca : C ∈ R) :
    tolerance G a C ε ∈ R := by
  have hw : W G ∈ R := R.div_mem
    (R.add_mem (R.sum_mem fun i _ => hg i) (R.sum_mem fun i _ => hg (i,i))) (by simp)
  exact R.mul_mem (R.mul_mem (R.mul_mem (by simp) aa) ea) (R.mul_mem ca hw)

/-- Both signed residual query types are rational at every state. -/
theorem query_rat (hg : RatVec G.adj) (ha : α ∈ R) (hp : 0 < α) (P : State V) :
    RatVec (err G α P) ∧ ∀ b, RatVec (localMat (err G α P) P.f b) := by
  have hq : RatVec (observed G.adj α) :=
    fun i => R.add_mem (R.sum_mem fun j _ => hg (i,j)) ha
  have hd (i : V) : 0 < observed G.adj α i :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => G.adj_nonneg _) hp
  have hr : RatVec (err G α P) := by
    intro p
    unfold err coarse full averaged density weight
    simp only [Pi.sub_apply,root_sq hd]
    exact R.sub_mem (hg p) (R.mul_mem (R.mul_mem (hq _) (hq _))
      (R.div_mem (R.sum_mem fun i _ => hg i)
        (R.sum_mem fun i _ => R.mul_mem (hq _) (hq _))))
  refine ⟨hr,fun b p => ?_⟩
  unfold localMat
  split
  · exact hr p
  · exact R.zero_mem

variable [Nonempty V]

theorem chosen_eq (hg : RatVec G.adj) (ha : α ∈ R) (hp : 0 < α) (eq : Agree Q Q')
    {k : ℕ} (hk : 0 < k) : chosen G α Q k hk = chosen G α Q' k hk := by
  have same (P : State V) : ask G α Q P = ask G α Q' P :=
    funext fun b => eq _ ((query_rat hg ha hp P).2 b)
  have it (i : ℕ) : iterate G α Q i = iterate G α Q' i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Uniform.step,Uniform.step,ih]
      unfold advance
      have tags (P : State V) : tag G α Q P = tag G α Q' P := by
        funext x
        unfold tag
        rw [same]
      exact congrArg (fun f => (⟨Set.range f,inferInstance,inferInstance,
        Set.rangeFactorization f⟩ : State V)) (tags (iterate G α Q' i))
  have scores : (fun i => amount G α Q (iterate G α Q i)) =
      (fun i => amount G α Q' (iterate G α Q' i)) := by
    funext i
    rw [it]
    unfold amount
    rw [same]
  have best : bestRound G α Q k hk = bestRound G α Q' k hk :=
    congrArg (fun f : ℕ → ℝ => ((Finset.range k).exists_min_image f
      (Finset.nonempty_range_iff.mpr hk.ne')).choose) scores
  unfold chosen
  rw [best,it]

theorem weakState_eq (hg : RatVec G.adj) (ha : α ∈ R) (hp : 0 < α) (eq : Agree Q Q')
    {k : ℕ} (hk : 0 < k) : weakState G α Q k hk = weakState G α Q' k hk := by
  have same (P : State V) : singleAsk G α Q P = singleAsk G α Q' P :=
    eq _ (query_rat hg ha hp P).1
  have it (i : ℕ) : walk G α Q i = walk G α Q' i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Uniform.next,Uniform.next,ih]
      unfold Uniform.grow
      have tags (P : State V) : singleTag G α Q P = singleTag G α Q' P := by
        funext x
        unfold singleTag
        rw [same]
      exact congrArg (fun f => (⟨Set.range f,inferInstance,inferInstance,
        Set.rangeFactorization f⟩ : State V)) (tags (walk G α Q' i))
  have scores : (fun i => singleAmount G α Q (walk G α Q i)) =
      (fun i => singleAmount G α Q' (walk G α Q' i)) := by
    funext i
    rw [it]
    unfold singleAmount
    rw [same]
  have best : bestWeak G α Q k hk = bestWeak G α Q' k hk :=
    congrArg (fun f : ℕ → ℝ => ((Finset.range k).exists_min_image f
      (Finset.nonempty_range_iff.mpr hk.ne')).choose) scores
  unfold weakState
  rw [best,it]

theorem construct_eq (hg : RatVec G.adj) (ha : η ∈ R) (eq : Agree Q Q')
    (b : Bool) (k : ℕ) : construct G Q b η k = construct G Q' b η k := by
  unfold construct
  split
  next ok =>
    have hr : pad V η ∈ R := R.div_mem ha (rc _)
    have hp := pad_pos (V := V) ok.2
    unfold run
    rw [chosen_eq hg hr hp eq,weakState_eq hg hr hp eq]
  next => rfl

variable {κ s : ℕ}

theorem weak_rational (he : 0 < ε) (ha : 1 ≤ a) (hc : 1 ≤ C) (hs : 1 / ε^2 ≤ a * (s+1))
    (pr : ∃ d, Pseudo G.adj d s (C * W G))
    (hk : 0 < κ) (oracle : RationalGuarantee Q κ)
    (hg : RatVec G.adj) (ea : ε ∈ R) (aa : a ∈ R) (ca : C ∈ R) :
    let η := tolerance G a C ε
    let h := weakSteps ε s
    let Y := construct G Q false η h
    scheduled G Q false η h ≤ Fintype.card V ∧ Function.Surjective Y.1.f ∧
    Fintype.card Y.1.J ≤ 2 ^ ⌊1 / ε^2⌋₊ ∧ ConstantOn Y.1.f Y.2 ∧
    ∀ D, |rect (G.adj - Y.2.adj) D| ≤ κ * (17 * η) := by
  intro δ h Y
  refine ⟨scheduled_bound G Q false δ h,construct_realized _ _ _ _ _,?_⟩
  obtain ⟨Q',eq,guarantee⟩ := extend hk oracle
  unfold Y δ
  rw [construct_eq hg (tolerance_rat hg ea aa ca) eq]
  exact (weak G Q' he ha hc hs pr (by exact_mod_cast hk : (1:ℝ) ≤ κ) guarantee).2

theorem strong_rational (he : 0 < ε) (ha : 1 ≤ a) (hc : 1 ≤ C) (hs : 1 / ε^2 ≤ a * (s+1))
    (pr : ∃ d, Pseudo G.adj d (tw s) (C * W G))
    (hk : 0 < κ) (oracle : RationalGuarantee Q κ)
    (hg : RatVec G.adj) (ea : ε ∈ R) (aa : a ∈ R) (ca : C ∈ R) :
    let η := tolerance G a C ε
    let h := strongSteps ε s
    let Y := construct G Q true η h
    scheduled G Q true η h ≤ Fintype.card V ^ 3 ∧ Function.Surjective Y.1.f ∧
    Fintype.card Y.1.J ≤ tw ⌊1 / ε^2⌋₊ ∧ ConstantOn Y.1.f Y.2 ∧
    ∀ D, Within Y.1.f D → tests (G.adj - Y.2.adj) D ≤ κ * (11 * η) := by
  intro δ h Y
  refine ⟨scheduled_bound G Q true δ h,construct_realized _ _ _ _ _,?_⟩
  obtain ⟨Q',eq,guarantee⟩ := extend hk oracle
  unfold Y δ
  rw [construct_eq hg (tolerance_rat hg ea aa ca) eq]
  exact (strong G Q' he ha hc hs pr (by exact_mod_cast hk : (1:ℝ) ≤ κ) guarantee).2

end GraphRegularity.Calibration
