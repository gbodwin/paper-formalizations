import Spanning.UncappedClique
import Spanning.PositiveRows
import Spanning.WeakScale

/-! Theorem 5.3 names the pp. 21–22 construction, including the first
vertex scan. The counterexample requires no hypothesis on query access. -/
namespace Spanning.ScanObstruction
open Finset Color Uncapped

theorem degree (n : ℕ) (v : Fin n) : deg (clique n) v = n-1 := by
  have h : (univ.filter fun w => Link (clique n) v w) = univ.erase v := by
    ext w
    simp only [Link,clique,mem_filter,mem_univ,true_and,mem_erase,and_true]
    exact ⟨fun a => a.elim (fun b => (ne_of_lt b).symm) ne_of_lt,
      fun b => (lt_or_gt_of_ne b).symm⟩
  unfold deg
  rw [h,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]

theorem late (A d : ℕ) :
    ∃ N : ℕ, ∀ t ≥ N, A*t*(1+Nat.clog 2 (t^2))^d < t^2 := by
  obtain ⟨N, h⟩ := Lower.Exposure.eventual_polylog (A^2+1) (2*d)
  refine ⟨N+1, fun t ht => ?_⟩
  have a := h (t^2) (by nlinarith)
  let L := 1+Nat.clog 2 (t^2)
  have b : (A*L^d)^2 < t^2 := by
    rw [mul_pow,← pow_mul,mul_comm d 2]
    apply lt_of_lt_of_le _ a
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by unfold L; positivity)
  have c : A*L^d < t := by nlinarith
  change A*t*L^d < t^2
  rw [mul_right_comm,pow_two t]
  exact Nat.mul_lt_mul_of_pos_right c (by omega)

/-- n=t², D=n−1, C=1 and r=1/t. The first conjunct precludes the
low-degree fallback. Every list visiting all vertices exceeds the proposed
preprocessing budget, even if no time is counted after that scan. -/
theorem full_scan (A d : ℕ) :
    ∃ N : ℕ, ∀ t ≥ N,
      let n := t^2
      let D := n-1
      n ≤ D^3 ∧ Simple (clique n) ∧ (∀ v, deg (clique n) v = D) ∧
      (0:ℚ) < 1/t ∧ (1:ℚ)/t ≤ D ∧
      ∀ xs : List (Fin n), (∀ v, v ∈ xs) →
        A*t*(1+Nat.clog 2 n)^d < xs.length := by
  obtain ⟨M, h⟩ := late A d
  refine ⟨M+3, fun t ht => ?_⟩
  intro n D
  have tn : 3 ≤ t := by omega
  have nn : 9 ≤ n := Nat.pow_le_pow_left tn 2
  have dn : 2 ≤ D := by unfold D; omega
  have tq : (1:ℚ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have dq : (1:ℚ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
  refine ⟨?_,fun e he => (mem_filter.mp he).2,degree n,by positivity,
    (div_le_self zero_le_one tq).trans dq,?_⟩
  · have x : n = D+1 := by unfold D; omega
    apply le_trans _ (Nat.pow_le_pow_right (show 0 < D by omega) (by decide : 2 ≤ 3))
    nlinarith
  · intro xs hx
    have cover : (univ : Finset (Fin n)) ⊆ xs.toFinset :=
      fun v _ => List.mem_toFinset.mpr (hx v)
    have k := (card_le_card cover).trans (List.toFinset_card_le xs)
    rw [card_univ,Fintype.card_fin] at k
    exact lt_of_lt_of_le (h t (by omega)) k

end Spanning.ScanObstruction
