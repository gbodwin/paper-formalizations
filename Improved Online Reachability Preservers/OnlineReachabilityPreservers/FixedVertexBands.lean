import OnlineReachabilityPreservers.FixedVertexBox

/-! Counting dyadic row ranges at fixed vertex count and original averages. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p k X q : ℕ}

open Classical in
/-- Count an interval if it contains a successful path count at most p. -/
noncomputable def fullFrozenBands (n p k X : ℕ) : Finset ℕ :=
  ((Icc 1 p).filter fun q => FullFrozenAt n q k X).image (Nat.log 2)

open Classical in
/-- Count lower left corners up to p where all exact budgets in
the entire 33/32 by 33/32 rectangle work. -/
noncomputable def fullFrozenBoxBands (n p k X : ℕ) : Finset ℕ :=
  ((Icc 1 p).filter fun q => FullFrozenBox n q k X).image (Nat.log 2)

open Classical in
private noncomputable def markedBands (P : ℕ → Prop) (p : ℕ) : Finset ℕ :=
  ((Icc 1 p).filter P).image (Nat.log 2)

private theorem band_step {P : ℕ → Prop} (fit : q ≤ p) (many : 64 ≤ q) (good : P q) :
    (markedBands P (q/2)).card+1 ≤ (markedBands P p).card := by
  classical
  have fresh : Nat.log 2 q ∉ markedBands P (q/2) := by
    intro h
    obtain ⟨a,ha,e⟩ := mem_image.mp h
    obtain ⟨pa,small⟩ := mem_Icc.mp (mem_filter.mp ha).1
    have h := Nat.log_mono_right (b := 2) (show a*2 ≤ q by omega)
    rw [Nat.log_mul_base (by decide) (by omega),e] at h
    omega
  have sub : insert (Nat.log 2 q) (markedBands P (q/2)) ⊆ markedBands P p :=
    insert_subset (mem_image.mpr ⟨q,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,fit⟩,good⟩,rfl⟩)
      (image_mono _ (filter_subset_filter _ (Icc_subset_Icc le_rfl (by omega))))
  simpa only [card_insert_of_notMem fresh] using card_le_card sub

private theorem halve_rows (many : 64 ≤ q) (rows : Fin q → List (Fin n))
    (ss : ∀ i, (rows i).Nodup) (ok : BridgeFree (Before rows) k) :
    ∃ part : Fin (q/2) → List (Fin n), (∀ i, (part i).Nodup) ∧ BridgeFree (Before part) k ∧
      32*(∑ i, (rows i).length) ≤ 65*(∑ i, (part i).length) := by
  obtain ⟨S,sub,fit,high⟩ := trim_weights_ratio (univ : Finset (Fin q))
    (fun i => (rows i).length) (by decide : 32 ≤ 65)
    (by simp; omega : 32*(univ : Finset (Fin q)).card ≤ 65*(q/2))
  obtain ⟨T,inc,_,size⟩ := exists_subsuperset_card_eq sub fit (by simp; omega)
  let e := T.orderEmbOfFin size
  refine ⟨rows ∘ e,fun i => ss _,?_,?_⟩
  · intro j hj
    exact ⟨fun b => (ok hj).false (b.mapPaths e e.injective (fun _ _ _ h => h))⟩
  · have total := high.trans (Nat.mul_le_mul_left _ (sum_le_sum_of_subset inc))
    conv_rhs at total => rw [← T.map_orderEmbOfFin_univ size, sum_map]
    exact total

private theorem step_estimate {H B C : ℕ} (cp : 0 < C) (qp : 0 < q)
    (ratio : 32*H ≤ 65*B) (prior : B^12 ≤ C*(q/2)^2) :
    H^12 < (C*2^11)*q^2 := by
  apply (mul_lt_mul_iff_right₀ (show 0 < (32:ℕ)^12*4 by positivity)).mp
  calc
    _ = (32*H)^12*4 := by ring
    _ ≤ (65*B)^12*4 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ratio _)
    _ ≤ 65^12*(C*(q/2)^2)*4 := by rw [mul_pow]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ prior)
    _ = 65^12*(C*(2*(q/2))^2) := by ring
    _ ≤ 65^12*(C*q^2) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    _ < (32^12*4*2^11)*(C*q^2) := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    _ = _ := by ring

/-- If the twelfth power of the mass grows faster than the square
of the path count, the excess is paid for by successful intervals. -/
private theorem marked_growth (P : ℕ → Prop) (ceiling : ℕ) (validMark : ∀ q, P q → FullFrozenAt n q k X)
    (descend : ∀ {w Z : ℕ}, 0 < w → w ≤ ceiling →
      ∀ s : Fin w → List (Fin n), (∀ i, (s i).Nodup) → BridgeFree (Before s) k →
      8*(n+w) < ∑ i, (s i).length → 1024*n^2*X^9 ≤ Z → Z*w^2 ≤ (∑ i, (s i).length)^12 →
      ∃ q ≤ w, 0 < q ∧ P q ∧ ∃ rows : Fin q → List (Fin n),
        (∀ i, (rows i).Nodup) ∧ BridgeFree (Before rows) k ∧ Z*q^2 ≤ (∑ i, (rows i).length)^12)
    (boundP : p ≤ ceiling) (hp : 0 < p) (fit : p ≤ n)
    (large : 64*n ≤ X) (seed : Fin p → List (Fin n)) (simple : ∀ i, (seed i).Nodup)
    (legal : BridgeFree (Before seed) k) (rich : 8*(n+p) < ∑ i, (seed i).length) :
    (∑ i, (seed i).length)^12 ≤ 1024*n^2*X^9*2^(11*(markedBands P p).card)*p^2 := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    let C := 1024*n^2*X^9
    let Z := C*2^(11*(markedBands P p).card)
    have hn := hp.trans_le fit
    by_contra! big
    change Z*p^2 < _ at big
    have inc : C ≤ Z := Nat.le_mul_of_pos_right _ (by positivity)
    obtain ⟨q,hq,pos,good,rows,ss,ok,score⟩ := descend hp boundP seed simple legal rich inc big.le
    have goodCopy := good
    obtain ⟨best,_,valid,free,top,mass,_⟩ := validMark q good
    let H := ∑ i, (best i).length
    change X ≤ H at mass
    have many : 64 ≤ q := by
      apply Nat.le_of_mul_le_mul_right _ hn
      calc
        _ ≤ H := large.trans mass
        _ ≤ ∑ _i : Fin q, n := sum_le_sum fun i _ => by
          rw [← List.toFinset_card_of_nodup (valid i).2]
          simpa using card_le_univ (best i).toFinset
        _ = q*n := by simp
    obtain ⟨part,sp,fp,ratio⟩ := halve_rows many best (fun i => (valid i).2) free
    change 32*H ≤ _ at ratio
    have prior := ih (q/2) (by omega) (by omega) (by omega) (by omega) part sp fp (by omega)
    have px : 0 < X := by omega
    have step := step_estimate (C := C*2^(11*(markedBands P (q/2)).card)) (by unfold C; positivity) pos ratio prior
    have count := band_step hq many goodCopy
    have bound : C*2^(11*(markedBands P (q/2)).card)*2^11 ≤ Z := by
      rw [mul_assoc,← pow_add,← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 11 count))
    exact (step.trans_le (Nat.mul_le_mul_right _ bound)).not_ge
      (score.trans (Nat.pow_le_pow_left (top rows ss ok) _))

theorem full_frozen_growth_account (three : 3 ≤ k) (hp : 0 < p) (fit : p ≤ n)
    (large : 64*n ≤ X) (seed : Fin p → List (Fin n)) (simple : ∀ i, (seed i).Nodup)
    (legal : BridgeFree (Before seed) k) (rich : 8*(n+p) < ∑ i, (seed i).length) :
    (∑ i, (seed i).length)^12 ≤ 1024*n^2*X^9*2^(11*(fullFrozenBands n p k X).card)*p^2 := by
  exact marked_growth (fun q => FullFrozenAt n q k X) n (fun _ h => h)
    (fun pos cap s ss ok rich low high => full_frozen_by_row_descent three pos cap
      (by omega) s ss ok rich low high) fit hp fit large seed simple legal rich

/-- Charge score growth to entire rectangles, leaving headroom
for the larger path budgets in each rectangle. -/
theorem full_frozen_box_growth (three : 3 ≤ k) (hp : 0 < p) (fit : 33*p ≤ 32*n)
    (large : 64*n ≤ X) (seed : Fin p → List (Fin n)) (simple : ∀ i, (seed i).Nodup)
    (legal : BridgeFree (Before seed) k) (rich : 8*(n+p) < ∑ i, (seed i).length) :
    (∑ i, (seed i).length)^12 ≤ 1024*n^2*X^9*2^(11*(fullFrozenBoxBands n p k X).card)*p^2 := by
  exact marked_growth (fun q => FullFrozenBox n q k X) p
    (fun q h => h n q le_rfl (by omega) le_rfl (by omega))
    (fun pos cap s ss ok rich low high => full_frozen_box_descent three pos
      (by omega) (by omega) s ss ok rich low high) le_rfl hp (by omega) large seed simple legal rich

/-- A simultaneous count up to any ceiling on the path budget. -/
theorem full_frozen_band_count {r : ℕ} (three : 3 ≤ k)
    (hp : 0 < p) (fit : p ≤ n) (hr : 64 ≤ r) :
    p^4 ≤ 2^46*n^3*r^9*2^(11*(fullFrozenBands n p k (r*n)).card) := by
  by_cases big : 2^46*n^3*r^9 ≤ p^4
  · have hn := hp.trans_le fit
    obtain ⟨rows,ss,ok,rich,score⟩ := fixed_vertex_seed hp fit (show 40 ≤ r by omega) big k
    have bound := full_frozen_growth_account three hp fit (Nat.mul_le_mul_right n hr) rows ss ok rich
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n^8*p^2 by positivity)
    calc
      _ = (n^4*p^3)^2 := by ring
      _ ≤ _ := (score.trans (Nat.mul_le_mul_left _ bound)).trans_eq (by ring)
  exact (le_of_not_ge big).trans (Nat.le_mul_of_pos_right _ (by positivity))

/-- For fixed r at least 1/11 of dyadic indices in the limit have a
successful exact path count. The statement counts indices, not paths. -/
theorem full_frozen_many_bands {r : ℕ} (three : 3 ≤ k) (hn : 0 < n) (hr : 64 ≤ r) :
    n ≤ 2^46*r^9*2^(11*(fullFrozenBands n n k (r*n)).card) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n^3 by positivity)
  calc
    _ = n^4 := by ring
    _ ≤ _ := (full_frozen_band_count three hn le_rfl hr).trans_eq (by ring)

/-- Count rectangles with a prescribed ceiling on the lower-left row count. -/
theorem full_frozen_box_count {r : ℕ} (three : 3 ≤ k)
    (hp : 0 < p) (fit : 33*p ≤ 32*n) (hr : 64 ≤ r) :
    p^4 ≤ 2^46*n^3*r^9*2^(11*(fullFrozenBoxBands n p k (r*n)).card) := by
  by_cases big : 2^46*n^3*r^9 ≤ p^4
  · have hn : 0 < n := by omega
    obtain ⟨rows,ss,ok,rich,score⟩ := fixed_vertex_seed hp (by omega) (show 40 ≤ r by omega) big k
    have bound := full_frozen_box_growth three hp fit (Nat.mul_le_mul_right n hr) rows ss ok rich
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n^8*p^2 by positivity)
    calc
      _ = (n^4*p^3)^2 := by ring
      _ ≤ _ := (score.trans (Nat.mul_le_mul_left _ bound)).trans_eq (by ring)
  exact (le_of_not_ge big).trans (Nat.le_mul_of_pos_right _ (by positivity))

/-- Use half the vertex count as the path ceiling. The lower
limiting fraction of dyadic indices with whole rectangles is at least 1/11. -/
theorem full_frozen_many_boxes {r : ℕ} (three : 3 ≤ k) (hn : 2 ≤ n) (hr : 64 ≤ r) :
    n ≤ 2^53*r^9*2^(11*(fullFrozenBoxBands n (n/2) k (r*n)).card) := by
  have count := full_frozen_box_count three (show 0 < n/2 by omega)
    (show 33*(n/2) ≤ 32*n by omega) hr
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n^3 by positivity)
  calc
    _ = n^4 := by ring
    _ ≤ (3*(n/2))^4 := Nat.pow_le_pow_left (by omega) _
    _ ≤ 128*(2^46*n^3*r^9*2^(11*(fullFrozenBoxBands n (n/2) k (r*n)).card)) := by
      rw [mul_pow]
      exact Nat.mul_le_mul (by decide) count
    _ = _ := by ring

end OnlineReachabilityPreservers
