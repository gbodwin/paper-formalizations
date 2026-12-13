import OnlineReachabilityPreservers.WindowRangeClip

/-! Three- and five-comparison entrances suffice through ten once
cycles of at most three comparisons have been removed. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.WindowRange
open Finset Detour TerminalCut WindowPair Comparison
local notation "Before" => SourceAudit.BeforeIn
variable {n p k : ℕ} {rows : Family n p}

theorem cut (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) k)
    (low : 7 ≤ k) (pos : 0 < mass rows) :
    ∃ outer kept : Family n p, (∀ i, (outer i).Sublist (rows i)) ∧
      (∀ i, (kept i).Sublist (outer i)) ∧ Reserved outer kept 2 ∧ Reserved outer kept 4 ∧
      NoCycle kept 2 ∧ mass rows ≤ 262144 * mass kept ∧
      ∀ v, (occurrences (fun i => (kept i).toFinset) v).card ≤ ceiling p (mass rows) := by
  obtain ⟨outer,sub,retain,cap⟩ := clip ss free (by omega) pos
  have simple (i) := (sub i).nodup (ss i)
  obtain ⟨part,left,cost,two,four⟩ := reserve_pair_at 4 simple
  have valid := localOrderAdmissible_of_sublist (half := true) ss
    (fun i => (left i).trans (sub i)) free
  obtain ⟨kept,right,pay,safe⟩ := eliminate_half_cycles part
    (fun i => (left i).nodup (simple i)) (by decide : 0 < 2) (fun _ h => valid (by omega))
  have down {t} (h : Reserved outer part t) : Reserved outer kept t := by
    intro i v R on poss
    obtain ⟨S,a,lt,e,off⟩ := h ((right i).subset on) poss
    refine ⟨S,a,lt,e,fun j hit => ?_⟩
    exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero
      ((right j).length_le.trans (by rw [off j hit]; rfl)))
  refine ⟨outer,kept,sub,fun i => (right i).trans (left i),down two,down four,safe,?_,?_⟩
  · norm_num at pay cost
    unfold mass at *
    omega
  intro v
  refine (card_le_card ?_).trans (cap v)
  intro i h
  simp only [mem_occurrences,List.mem_toFinset] at h ⊢
  exact (left i).subset ((right i).subset h)

/-- The ratio in the local packing theorem can be expressed using
only the original degree ceiling and total mass. -/
def ratio (n p M : ℕ) := ceiling p M / max 1 (M/262144/n)

theorem ratio_le (n p M : ℕ) : ratio n p M ≤ p :=
  (Nat.div_le_self ..).trans (min_le_left ..)

theorem ratio_dense {M : ℕ} (hn : 0 < n) (dense : n ≤ M) :
    ratio n p M ≤ 524288 * (8 + 2*(n*p^2/M^2)) := by
  let q := max 1 (M/262144/n)
  let R := ratio n p M
  let u := n*p^2/M^2
  have pos := hn.trans_le dense
  have cap : R*q ≤ 6+2*p^2/M :=
    (Nat.div_mul_le_self (ceiling p M) q).trans (min_le_right ..)
  have room : M ≤ 524288*q*n := by
    have top := Nat.lt_mul_div_succ (M/262144) hn
    have lo := Nat.lt_mul_div_succ M (by decide : 0 < 262144)
    have up : M/262144/n+1 ≤ 2*q := Nat.add_le_add (le_max_right ..) (le_max_left ..) |>.trans
      (show q+q ≤ 2*q by omega)
    have step := top.trans_le (Nat.mul_le_mul_left n up)
    rw [mul_left_comm,mul_comm n] at step
    rw [mul_assoc 524288]
    omega
  have bound : (R*q)*M ≤ 6*M+2*p^2 := by
    refine (Nat.mul_le_mul_right M cap).trans ?_
    rw [add_mul]
    exact Nat.add_le_add_left (Nat.div_mul_le_self ..) _
  apply Nat.le_of_mul_le_mul_right _ (pow_pos pos 2)
  calc
    R*M^2 ≤ R*M*(524288*q*n) := by rw [pow_two,← mul_assoc]; exact Nat.mul_le_mul_left _ room
    _ = 524288*(R*q*M*n) := by ring
    _ ≤ 524288*((6*M+2*p^2)*n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ bound)
    _ ≤ 524288*((8+2*u)*M^2) := by
      apply Nat.mul_le_mul_left
      have a := Nat.mul_le_mul_left (6*M) dense
      have b : n*p^2 < M^2*(u+1) := Nat.lt_mul_div_succ _ (pow_pos pos 2)
      nlinarith
    _ = _ := by rw [← mul_assoc]

end OnlineReachabilityPreservers.WindowRange
