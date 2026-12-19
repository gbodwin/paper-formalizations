import OnlineReachabilityPreservers.RouteFanPacking

/-! Exact cost of the weighted test on nonempty fans, even allowing
arbitrary ordered restrictions, weights and positive clipping thresholds. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Shore.Fan
open Finset HalfCrossing Comparison
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {q r : ℕ}
local notation "V" => Fin (q+2)
local notation "I" => Fin (2*q+1)

theorem isolated {s : Family (q+2) (2*q+1)} (sub : ∀ i, (s i).Sublist (rows q i))
    (c : V → ℕ) (t : I × V) (ne : t ≠ (last q,1)) : charge s 2 c t = 0 := by
  have lift {i x y} (b : Before s i x y) := listBefore_of_sublist ((valid q).2.1 i).2 (sub i) b
  unfold charge
  apply sum_eq_zero
  intro x _
  split
  next o =>
    have empty : tails s t = ∅ := by
      apply eq_empty_of_forall_notMem
      intro z hz
      obtain ⟨j,_,b⟩ := (mem_filter.mp hz).2
      have a := (step (lift o.1)).2
      have h := (step (lift b)).1
      have e := edge_spec t.1
      have f := edge_spec j
      have one : (1 : V).val = 1 := by simp
      apply ne
      apply Prod.ext
      · exact Fin.ext (show t.1.val = 2*q by omega)
      · change t.2 = (1 : V)
        omega
    rw [empty,card_empty,mul_zero]
  next => rfl

theorem upper {s : Family (q+2) (2*q+1)} (sub : ∀ i, (s i).Sublist (rows q i))
    (c : V → ℕ) (T : ℕ) : clipped s 2 c T ≤ T := by
  unfold clipped
  by_cases on : (last q, (1 : V)) ∈ pieceIncidences s univ
  · rw [sum_eq_single_of_mem (last q,(1:V)) on (fun t _ ne => by simp [isolated sub c t ne])]
    exact min_le_left ..
  · rw [sum_eq_zero (fun t ht => by
      have ne : t ≠ (last q,1) := fun eq => on (eq ▸ ht)
      simp [isolated sub c t ne])]
    exact Nat.zero_le _

theorem price (w : WeightedTest (rows q) r) : 4*q+2 ≤ r := by
  obtain ⟨s,sub,_,c,T,pt,pass⟩ := w
  rw [width,total] at pass
  exact Nat.le_of_mul_le_mul_right ((Nat.le_add_right _ _).trans
    (pass.trans (Nat.mul_le_mul_left r (upper sub c T)))) pt

theorem weighted_iff (hq : 0 < q) : WeightedTest (rows q) r ↔ 4*q+2 ≤ r := by
  refine ⟨price,fun hr => ?_⟩
  let c : V → ℕ := fun x => if x = 0 then 1 else 0
  let t : I × V := (last q,1)
  have all : direct (rows q) 0 = univ := by
    apply eq_univ_of_forall
    intro z
    have one : (1 : V).val = 1 := by simp
    have zero : (0 : V).val = 0 := rfl
    by_cases a : z = 0
    · subst z
      exact mem_insert_self ..
    by_cases b : z = 1
    · subst z
      exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,last q,(top q).1⟩)
    let k : Fin q := ⟨z.val-2,by omega⟩
    have e : z = leaf k := Fin.ext (show z.val = z.val-2+2 by omega)
    rw [e]
    exact (branch k).1
  have cap : capacity (rows q) c = 0 := by
    unfold capacity
    apply sum_eq_zero
    intro x _
    by_cases h : x = 0
    · simp [h,all]
    · simp [c,h]
  have tail : 0 < (tails (rows q) t).card :=
    card_pos.mpr ⟨_,(branch (⟨0,hq⟩ : Fin q)).2.1⟩
  have pos : 1 ≤ charge (rows q) 2 c t := by
    unfold charge
    apply le_trans _ (single_le_sum (f := fun x =>
      if opening (rows q) 2 x t then c x * (tails (rows q) t).card else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ (0 : V)))
    rw [ite_eq_left (top q).2]
    simpa [c] using tail
  have clip : 1 ≤ clipped (rows q) 2 c 1 := by
    have ht : t ∈ pieceIncidences (rows q) univ :=
      mem_pieceIncidences.mpr ⟨mem_univ _,(top q).1.2.1⟩
    exact (le_min le_rfl pos).trans (single_le_sum (f := fun u =>
      min 1 (charge (rows q) 2 c u)) (fun _ _ => Nat.zero_le _) ht)
  refine ⟨rows q,fun _ => List.Sublist.refl _,linear,c,1,by decide,?_⟩
  rw [width,total,cap,mul_zero,add_zero]
  exact Nat.mul_le_mul hr clip

theorem separation (hq : 0 < q) :
    LiteralHalf 6 (rows q) ∧ PackingTest (rows q) 4 ∧
    ∀ r, WeightedTest (rows q) r ↔ 4*q+2 ≤ r :=
  ⟨valid q,packing hq,fun _ => weighted_iff hq⟩

end OnlineReachabilityPreservers.Shore.Fan
