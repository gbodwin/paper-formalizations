import OnlineReachabilityPreservers.LarchCycles

/-! Sufficient conditions in terms of total cycle lengths and of local cycle degrees. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Larch
open Finset Detour
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [DecidableEq I] [DecidableEq V] {rows : I → List V}
variable [Fintype I] [Fintype V] {h r d : ℕ}

def Budget (rows : I → List V) (h : ℕ) : Prop :=
  let A := pieceIncidences rows univ
  4*(A.card : ℝ) ≤ 7*value A (cycles rows h)

theorem of_mean (clear : NoCycle rows r) (enough : 4 ≤ 7*rate (2*r+3) d)
    (cost : ∑ s ∈ cycles rows h, s.card ≤ d*(pieceIncidences rows univ).card) :
    Budget rows h := by
  let A := pieceIncidences rows univ
  have large (e) (m : e ∈ cycles rows h) : 2*r+3 ≤ w e := by
    have := (lengths m clear).1
    unfold w
    omega
  calc
    4*(A.card : ℝ) ≤ 7*rate (2*r+3) d * A.card :=
      mul_le_mul_of_nonneg_right enough (by positivity)
    _ = 7*((A.card : ℝ)*rate (2*r+3) d) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (average (fun _ => inside) large cost) (by norm_num)

theorem of_three (cost : ∑ s ∈ cycles rows h, s.card ≤ 3*(pieceIncidences rows univ).card) :
    Budget rows h := of_mean (trivial_clear rows) four cost

theorem of_ten (clear : NoCycle rows 1)
    (cost : ∑ s ∈ cycles rows h, s.card ≤ 10*(pieceIncidences rows univ).card) :
    Budget rows h := of_mean clear six cost

theorem triangles (clear : NoCycle rows 1)
    (count : 3*(cycles rows 2).card ≤ 5*(pieceIncidences rows univ).card) : Budget rows 2 := by
  apply of_ten clear
  have eq : ∑ s ∈ cycles rows 2, s.card = (cycles rows 2).card*6 := by
    calc
      _ = ∑ _s ∈ cycles rows 2, 6 := sum_congr rfl fun s m => by
        have := lengths m clear
        omega
      _ = _ := by simp
  omega

theorem core (ss : ∀ i, (rows i).Nodup) (hcost : Budget rows h) :
    ∃ kept, (∀ i, List.Sublist (kept i) (rows i)) ∧
      4*(∑ i, (rows i).length) ≤ 7*(∑ i, (kept i).length) ∧ NoCycle kept h := by
  let A := pieceIncidences rows univ
  have pos (s) (m : s ∈ cycles rows h) : s.Nonempty := by
    have := (lengths m (trivial_clear rows)).1
    exact card_pos.mp (by omega)
  obtain ⟨B,sub,le,ok⟩ := independent (fun _ => inside) pos
  let kept := erasePieceIncidences rows (A \ B)
  have part := erasePieceIncidences_sublist rows (A \ B)
  have eq : pieceIncidences kept univ = B := by
    ext t
    have imp : t ∈ B → t.2 ∈ rows t.1 := fun m => (mem_pieceIncidences.mp (sub m)).2
    simp only [kept,A,mem_pieceIncidences,mem_univ,true_and,mem_erasePieceIncidences,mem_sdiff]
    tauto
  refine ⟨kept,part,?_,avoid_cycles ss part (by rw [eq]; exact ok)⟩
  have ratio : 4*(A.card : ℝ) ≤ 7*B.card :=
    le_trans hcost (mul_le_mul_of_nonneg_left le (by norm_num))
  rw [← eq,pieceIncidences_card (fun i => (part i).nodup (ss i))] at ratio
  unfold A at ratio
  rw [pieceIncidences_card ss] at ratio
  exact_mod_cast ratio


theorem rate_nonneg (q n : ℕ) : 0 ≤ rate q n := by
  induction n with
  | zero => rw [rate_zero]; norm_num
  | succ n ih => rw [rate_succ]; positivity

private theorem first_rate (q : ℕ) : 1 ≤ 4 * rate q 1 ^ q := by
  have floor (n : ℕ) (le : n+n ≤ q+1) : 1/2 ≤ rate q 1 ^ n := by
    have size : (n : ℝ)+n ≤ q+1 := by exact_mod_cast le
    have lo : (-2 : ℝ) ≤ -1/((q : ℝ)+1) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [(Nat.cast_nonneg (α := ℝ) q)]
    have eq : rate q 1 = 1 + -1/((q : ℝ)+1) := by
      rw [rate_succ,rate_zero]
      push_cast
      field_simp
      ring
    rw [eq]
    refine le_trans ?_ (one_add_mul_le_pow lo n)
    field_simp
    linarith
  have h := mul_le_mul (floor (q/2) (by omega)) (floor (q-q/2) (by omega))
    (by norm_num) (pow_nonneg (rate_nonneg ..) _)
  rw [← pow_add,show q/2+(q-q/2) = q by omega] at h
  linarith

theorem power (q d : ℕ) (pd : 0 < d) : 1 ≤ 4*(d : ℝ) * rate q d ^ q := by
  induction d, pd using Nat.le_induction with
  | base => simpa using first_rate q
  | succ d hd ih =>
    let x := (d+1 : ℝ)*q+1
    have big : 1 ≤ x := by unfold x; exact le_add_of_nonneg_left (by positivity)
    have pos : 0 < x := by linarith
    have low : -2 ≤ -1/x := (le_div_iff₀ pos).mpr (by linarith)
    have next : (d : ℝ) ≤ (d+1 : ℝ)*(1 + -1/x)^q := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (one_add_mul_le_pow low q) (by positivity))
      field_simp
      unfold x
      linarith
    have eq : (d+1 : ℝ)*q / ((d+1 : ℝ)*q+1) = 1 + -1/x := by
      unfold x
      field_simp
      ring
    rw [rate_succ,eq,mul_pow,Nat.cast_succ]
    refine ih.trans ?_
    rw [← mul_assoc,mul_assoc 4 ((d:ℝ)+1)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left next (by norm_num : (0:ℝ) ≤ 4))
      (pow_nonneg (rate_nonneg ..) _)

theorem exponential (clear : NoCycle rows r) (pd : 0 < d)
    (small : 4*d*4^(2*r+3) ≤ 7^(2*r+3))
    (cost : ∑ s ∈ cycles rows h, s.card ≤ d*(pieceIncidences rows univ).card) :
    Budget rows h := by
  apply of_mean clear _ cost
  let q := 2*r+3
  change (4:ℝ) ≤ 7 * rate q d
  apply (pow_le_pow_iff_left₀ (by norm_num) (mul_nonneg (by norm_num) (rate_nonneg ..))
    (show q ≠ 0 by unfold q; omega)).mp
  have le : 4*(d : ℝ)*4^q ≤ (7:ℝ)^q := by exact_mod_cast small
  calc
    _ ≤ 4^q*(4*(d : ℝ)*rate q d^q) := le_mul_of_one_le_right (by positivity) (power q d pd)
    _ = (4*(d : ℝ)*4^q)*rate q d^q := by ring
    _ ≤ 7^q*rate q d^q := mul_le_mul_of_nonneg_right le (pow_nonneg (rate_nonneg ..) _)
    _ = _ := (mul_pow ..).symm
end OnlineReachabilityPreservers.Larch
