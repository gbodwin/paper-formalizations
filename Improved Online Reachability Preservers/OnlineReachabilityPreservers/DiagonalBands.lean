import OnlineReachabilityPreservers.DiagonalGrowth

/-! Counting diagonal scales with constant retention for both input conventions. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p N k : ℕ} {half : Bool}

private theorem diagonal_first_step {paths : Fin p → List (Fin n)} {i : Fin p}
    (simple : (paths i).Nodup) (long : 2 ≤ (paths i).length) :
    Before paths i ((paths i)[0]'(by omega)) ((paths i)[1]'(by omega)) := by
  refine ⟨List.getElem_mem _,List.getElem_mem _,?_⟩
  simpa only [simple.idxOf_getElem] using (show (0 : ℕ) < 1 by decide)

/-- If paths are no more numerous than vertices, the indexed maximum
can be attained by distinct nonempty paths. Use a separate singleton
for each row of length below two. -/
theorem indexed_maximum_literal_of_le (half : Bool) (two : 2 ≤ k) (hp : 0 < p) (fit : p ≤ n) :
    ∃ rows : Fin p → List (Fin n), Function.Injective rows ∧
      (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧ localOrderAdmissible half k rows ∧
      (∀ other : Fin p → List (Fin n), (∀ i, (other i).Nodup) →
        localOrderAdmissible half k other → (∑ i, (other i).length) ≤ ∑ i, (rows i).length) ∧
      n ≤ ∑ i, (rows i).length := by
  obtain ⟨paths,ss,ok,top,dense,_⟩ := localOrderExtremal_isDense n p k half (hp.trans_le fit) hp
  let rows (i : Fin p) := if 2 ≤ (paths i).length then paths i else [Fin.castLE fit i]
  have step {i x y} (h : Before rows i x y) : Before paths i x y := by
    by_cases big : 2 ≤ (paths i).length
    · simpa only [SourceAudit.BeforeIn,rows,ite_eq_left big] using h
    have hx : x = Fin.castLE fit i := by simpa [rows,big] using h.1
    have hy : y = Fin.castLE fit i := by simpa [rows,big] using h.2.1
    exact (listBefore_ne h (hx.trans hy.symm)).elim
  have legal : localOrderAdmissible half k rows := by
    cases half
    · intro j hj
      exact ⟨fun b => (ok hj).false (b.mapPaths id Function.injective_id (fun _ _ _ h => step h))⟩
    · intro j hj b earlier
      exact ok hj (b.mapPaths id Function.injective_id (fun _ _ _ h => step h)) earlier
  have hf : HalfBridgeFree (Before paths) k := by
    cases half
    · exact BridgeFree.halfFree ok
    · exact ok
  have inj : Function.Injective rows := by
    intro i j eq
    by_cases a : 2 ≤ (paths i).length <;> by_cases b : 2 ≤ (paths j).length
    · simp only [rows,ite_eq_left a,ite_eq_left b] at eq
      by_contra ne
      have h := diagonal_first_step (ss i) a
      exact no_parallel_list_steps hf two ne h (by unfold SourceAudit.BeforeIn; rw [← eq]; exact h)
    · have len := congrArg List.length eq
      simp [rows,a,b] at len
      omega
    · have len := congrArg List.length eq
      simp [rows,a,b] at len
      omega
    · exact Fin.castLE_injective fit (by simpa [rows,a,b] using eq)
  have mass : (∑ i, (paths i).length) ≤ ∑ i, (rows i).length := by
    apply sum_le_sum
    intro i _
    unfold rows
    split
    · exact le_rfl
    · simp only [List.length_cons,List.length_nil]; omega
  refine ⟨rows,inj,?_,legal,fun other s a => (top other s a).trans mass,dense.trans mass⟩
  intro i
  unfold rows
  split
  · exact ⟨List.ne_nil_of_length_pos (by omega),ss i⟩
  · simp

/-- A single output with the four bounds at its own averages.
For each pair of budgets there is an exact literal competitor of at
least the output mass and the upper bound covers all indexed inputs. -/
def DiagonalCleaningBand (half : Bool) (k n : ℕ) : Prop :=
  ∃ v ≤ n, ∃ q ≤ n, ∃ clean : Fin q → List (Fin v),
    Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
    localOrderAdmissible half k clean ∧ listOutputAverageCaps clean ∧
    ∀ N P : ℕ, n ≤ P → P ≤ N → N ≤ 2*n →
      (∃ rows : Fin P → List (Fin N), Function.Injective rows ∧
        (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧ localOrderAdmissible half k rows ∧
        (∑ i, (clean i).length) ≤ ∑ i, (rows i).length) ∧
      (∀ other : Fin P → List (Fin N), (∀ i, (other i).Nodup) →
        localOrderAdmissible half k other →
        (∑ i, (other i).length) ≤ (4*(18*(25600*(4*(2*2^24)^2))))*(∑ i, (clean i).length))

theorem diagonal_band_of_growth {a B : ℕ} (two : 2 ≤ k) (hn : 0 < n) (scale : n = 2^24*a)
    (bound : ∀ rows : Fin a → List (Fin a), (∀ i, (rows i).Nodup) →
      localOrderAdmissible half k rows → (∑ i, (rows i).length) ≤ B)
    (paths : Fin n → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (legal : localOrderAdmissible half k paths)
    (gain : 4*(2^24*B) ≤ ∑ i, (paths i).length) : DiagonalCleaningBand half k n := by
  obtain ⟨base,dist,valid,ok,top,dense⟩ := indexed_maximum_literal_of_le half two hn le_rfl
  have ss := fun i => (valid i).2
  have result := simultaneous_growth_cleaning (by decide : 0 < (2:ℕ)^24) scale scale bound hn hn
    base ss ok dense dense (gain.trans (top paths simple legal))
  obtain ⟨v,hv,q,hq,clean,inj,ne,simp',free,keep,under,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention
      (retention := 25600*(4*(2*2^24)^2)) base dist (fun i => (valid i).1) ss ok two hn hn dense
      (fun _ => result)
  refine ⟨v,hv,q,hq,clean,inj,fun i => ⟨ne i,simp' i⟩,free,caps,?_⟩
  intro N P lo fit hi
  obtain ⟨rows,d,r,l,m,_⟩ := indexed_maximum_literal_of_le half two (hn.trans_le lo) fit
  obtain ⟨bigger,sb,ab,total⟩ := exists_disjoint_copies_with_budgets (t := 1) base ss ok
    (by simpa using lo.trans fit : 1*n ≤ N) (by simpa using lo : 1*n ≤ P)
  rw [one_mul] at total
  refine ⟨⟨rows,d,r,l,under.trans (total.symm.trans_le (m bigger sb ab))⟩,?_⟩
  intro other s a
  rw [mul_assoc 4]
  exact (scaled_rectangle_mass_bound (by decide : 0 < 2) (by decide : 0 < 2) top
    hi (fit.trans hi) other s a).trans (Nat.mul_le_mul_left 4 keep)

open Classical in
noncomputable def diagonalCleaningBands (half : Bool) (k m : ℕ) : Finset ℕ :=
  (range (m+1)).filter fun j => DiagonalCleaningBand half k (2^j)

private theorem diagonal_step {X Y a b c : ℕ}
    (h : X ≤ 2^a * Y) (prior : Y^12 ≤ 2^b) (cost : a*12+b ≤ c) : X^12 ≤ 2^c := by
  calc
    _ ≤ (2^a*Y)^12 := Nat.pow_le_pow_left h _
    _ ≤ 2^(a*12+b) := by rw [mul_pow,pow_add,pow_mul]; exact Nat.mul_le_mul_left _ prior
    _ ≤ _ := Nat.pow_le_pow_right (by decide) cost

/-- A successful scale costs at most two bits of growth. At a failing
scale one can go back 24 steps at a cost of at most 26 bits. -/
theorem diagonal_growth_account (half : Bool) (two : 2 ≤ k) (m : ℕ)
    (paths : Fin (2^m) → List (Fin (2^m))) (simple : ∀ i, (paths i).Nodup)
    (legal : localOrderAdmissible half k paths) :
    (∑ i, (paths i).length)^12 ≤ 2^(13*m+11*(diagonalCleaningBands half k m).card+253) := by
  classical
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases early : m < 24
    · have size : (∑ i, (paths i).length) ≤ 2^m * 2^m := calc
        _ ≤ ∑ _i : Fin (2^m), 2^m := by
          apply sum_le_sum
          intro i _
          rw [← List.toFinset_card_of_nodup (simple i)]
          simpa using card_le_univ (paths i).toFinset
        _ = _ := by simp [sum_const,smul_eq_mul]
      rw [← pow_add] at size
      refine (Nat.pow_le_pow_left size 12).trans ?_
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    by_cases good : DiagonalCleaningBand half k (2^m)
    · let j := m-1
      have step : m = j+1 := by unfold j; omega
      have cost : (diagonalCleaningBands half k m).card =
          (diagonalCleaningBands half k j).card + 1 := by
        have fresh : m ∉ diagonalCleaningBands half k j := by
          simp [diagonalCleaningBands,step]
        have sets : diagonalCleaningBands half k m = insert m (diagonalCleaningBands half k j) := by
          unfold diagonalCleaningBands
          rw [range_add_one,filter_insert,ite_eq_left good,← step]
        rw [sets,card_insert_of_notMem fresh]
      have eq : 2^m = 2*2^j := by rw [step,pow_succ']
      obtain ⟨rows,ss,ok,top,_,_⟩ := localOrderExtremal_isDense (2^j) (2^j) k half
        (by positivity) (by positivity)
      have upper := scaled_rectangle_mass_bound (by decide : 0 < 2) (by decide : 0 < 2)
        top eq.le eq.le paths simple legal
      exact diagonal_step (a := 2) upper (ih j (by omega) rows ss ok) (by omega)
    · let j := m-24
      have step : m = 24+j := by unfold j; omega
      have cost : (diagonalCleaningBands half k j).card ≤ (diagonalCleaningBands half k m).card :=
        card_le_card (filter_subset_filter _ (range_mono (by omega)))
      have eq : 2^m = 2^24*2^j := by rw [step,pow_add]
      obtain ⟨rows,ss,ok,top,_,_⟩ := localOrderExtremal_isDense (2^j) (2^j) k half
        (by positivity) (by positivity)
      have upper : (∑ i, (paths i).length) ≤ 2^26 * (∑ i, (rows i).length) := by
        by_contra! big
        apply good
        apply diagonal_band_of_growth two (by positivity) eq top paths simple legal
        rw [← mul_assoc]
        exact big.le
      exact diagonal_step upper (ih j (by omega) rows ss ok) (by omega)

/-- Among the dyadic scales 0 through m at least (m-294)/11 work.
This counts whole triangles of integer budgets. The exclusion rule
and cutoff are fixed throughout the count. -/
theorem many_diagonal_cleaning_bands (half : Bool) (two : 2 ≤ k) (m : ℕ) :
    m ≤ 294+11*(diagonalCleaningBands half k m).card := by
  classical
  by_cases early : m < 18
  · omega
  let t := m/6
  let w := 2^t
  have pw : 8 ≤ w := Nat.pow_le_pow_right (by decide : 0 < 2) (by unfold t; omega : 3 ≤ t)
  have scale : 0 < w^6 := by unfold w; positivity
  have dense : 8*w^6 ≤ w^7 := by
    rw [show w^7 = w*w^6 by ring]
    exact Nat.mul_le_mul_right _ pw
  have bound : (w^7)^6 ≤ 512*(w^6*w^6)^3*max (w^6) (w^6) := by
    rw [max_self]
    calc
      _ = 1*(w^6*w^6)^3*w^6 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  obtain ⟨a,ha,b,hb,rows,_,valid,free,low,_,_⟩ :=
    exists_frozen_full_all_of_symmetric_density scale scale dense dense bound
  have legal : localOrderAdmissible half k rows := by
    have full : BridgeFree (Before rows) k := fun j _ => free j
    cases half
    · exact full
    · exact full.halfFree
  have eq : w^6 = 2^(6*t) := by unfold w; rw [← pow_mul,mul_comm]
  obtain ⟨out,ss,ok,total⟩ := exists_disjoint_copies_with_budgets (t := 1) rows
    (fun i => (valid i).2) legal (by rw [one_mul]; exact ha.trans_eq eq : 1*a ≤ 2^(6*t))
      (by rw [one_mul]; exact hb.trans_eq eq : 1*b ≤ 2^(6*t))
  rw [one_mul] at total
  rw [← total] at low
  have upper := diagonal_growth_account half two (6*t) out ss ok
  have exp : 2^(t*7*12) ≤ 2^(3*12+(13*(6*t)+11*(diagonalCleaningBands half k (6*t)).card+253)) := by
    rw [pow_add,pow_mul 2 3,pow_mul 2 (t*7),pow_mul 2 t]
    exact (Nat.pow_le_pow_left low 12).trans (by
      rw [mul_pow]; exact Nat.mul_le_mul_left _ upper)
  have count := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp exp
  have mono : (diagonalCleaningBands half k (6*t)).card ≤ (diagonalCleaningBands half k m).card :=
    card_le_card (filter_subset_filter _ (range_mono (by unfold t; omega)))
  have rem : m ≤ 6*t+5 := by unfold t; omega
  omega

end OnlineReachabilityPreservers
