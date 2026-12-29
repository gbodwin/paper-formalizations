import AxisBranches
namespace GraphRegularity.Gate.Axis.Loop
open Addr Machine Cost Algorithmic Algorithmic.Quad
variable {n b : ℕ} {M : MatrixQ n} {u : DistQ n}

def time (n b k : ℕ) := k*stage n b (2*n)+1
theorem eliminateT (hm : WL.Sized b M) (hu : WL.Sized b u)
    {k d : ℕ} {l : List (VecQ n)} (hl : l.length ≤ k) (hk : k ≤ 2*n)
    (h : Safe (form (pack M) (pack u)) d k (l.map pack)) :
    let w := precision n (b+d)
    Within step (time n (b+d) k) (next w M u l) (result w M u (eliminate M u k l).1) := by
  intro w
  induction k generalizing l with
  | zero =>
    have e : l = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hl)
    subst l
    rw [time,zero_mul]
    exact .one rfl
  | succ k ih =>
    cases l with
    | nil =>
      exact (Within.one (f := step) (x := next w M u []) rfl).mono (Nat.le_add_left _ _)
    | cons x l =>
      rw [List.map_cons,Safe] at h
      rw [List.length_cons] at hl
      have len : l.length ≤ k := by omega
      have cap := mono n (b+d) (show l.length ≤ 2*n by omega)
      have e : (equation M u x x).value = 0 ↔ (form (pack M) (pack u)).q (pack x) = 0 := by
        rw [← Rat.cast_eq_zero (α := ℝ) (p := (equation M u x x).value),equation_eq]; rfl
      have small (a : VecQ n) (ha : a ∈ x::l) : WL.Sized (b+d) a := fun i =>
        (h.1 (pack a) (by rw [← List.map_cons]; exact List.mem_map.mpr ⟨a,ha,rfl⟩) i).mono
          (Nat.le_add_left _ _)
      have hx := small x (by simp)
      have hy := fun y (p : y ∈ l) => small y (List.mem_cons_of_mem _ p)
      have m := hm.mono (Nat.le_add_right b d)
      have t := hu.mono (Nat.le_add_right b d)
      rw [time,Nat.succ_mul,Nat.add_comm (k * _),Nat.add_assoc,eliminate]
      split
      · rename_i neg
        exact (negative m t hx l neg).mono (cap.trans (Nat.le_add_right _ _))
      · rename_i hn
        split
        · rename_i hz
          have z := (zero m t hx l hy hz).mono cap
          dsimp only
          cases r : (Machine.probe M u x l).1 with
          | none =>
            rw [r] at z
            exact z.trans (ih len (by omega) (h.2.1 (e.mp hz)))
          | some y =>
            rw [r] at z
            dsimp only
            rw [lastRow_eq]
            exact z.mono (Nat.le_add_right _ _)
        · rename_i hz
          rw [freeze_eq]
          refine ((positive m t hx l hy hn hz).mono cap).trans (ih (by simpa) (by omega) ?_)
          have v := h.2.2 (mt e.mpr hz)
          simpa only [List.map_map,Function.comp_def,project_eq] using v

def budget (n b : ℕ) := time n (b+stored n b b) (2*n)
theorem pivots (hm : WL.Sized b M) (hu : WL.Sized b u) (l : Axes n) (hl : l.Nodup) :
    let w := WL.pivotWidth n b
    let v := (eliminate M u (2*n) (l.map unitVec)).1
    (Trace.advance step)^[budget n b] (next w M u (l.map unitVec)) = result w M u v :=
  (eliminateT hm hu (by rw [List.length_map]; exact WL.len hl) le_rfl
    (order_safe hm hu _ hl)).run rfl
end GraphRegularity.Gate.Axis.Loop
