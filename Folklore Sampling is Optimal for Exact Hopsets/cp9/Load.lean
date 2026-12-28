import Charging
import Schedule
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

namespace BH
open Finset

def disp (k d t : ℕ) := ∑ i ∈ range t, step k i d

theorem disp_succ (k d t : ℕ) : disp k d (t+1) = disp k d t + step k t d := sum_range_succ _ _

theorem disp_le {t k : ℕ} (d : ℕ) (ht : t ≤ 2^k) : disp k d t ≤ d := by
  exact (sum_le_sum_of_subset (range_mono ht)).trans (total k d).le

theorem step_mono (k i : ℕ) {d e : ℕ} (h : d ≤ e) : step k i d ≤ step k i e := by
  induction k generalizing i with
  | zero => exact h
  | succ k ih =>
    simp only [step]
    have := ih (i/2)
    omega

theorem recover (k d e s z : ℕ) (hde : d ≤ e)
    (hs : disp k d (s+z) + disp k e s = disp k e (s+z) + disp k d s) :
    ∀ i, s ≤ i → i < s+z → step k i d = step k i e := by
  have mono (a : ℕ) : disp k d (s+a) + disp k e s ≤ disp k e (s+a) + disp k d s := by
    induction a with
    | zero => simp [Nat.add_comm]
    | succ a ih =>
      rw [← Nat.add_assoc, disp_succ, disp_succ]
      have := step_mono k (s+a) hde
      omega
  induction z with
  | zero => omega
  | succ z ih =>
    rw [← Nat.add_assoc, disp_succ, disp_succ] at hs
    have := step_mono k (s+z) hde
    have := mono z
    intro i hi hi'
    by_cases hj : i = s+z
    · subst i; omega
    exact ih (by omega) i hi (by omega)

variable {V : Type} {w : ℕ}
abbrev Label (w : ℕ) := Fin w × Fin w

def onRoute (k : ℕ) (h r : V → ℕ) (j : Label w) (u : V) : Prop :=
  r u = j.1.val + disp k j.2.val (h u)

theorem load_bound (k : ℕ) (h r : V → ℕ) (hh : ∀ u, h u ≤ 2^k) (e : V × V) :
    ∑ j : Label w, charge h (onRoute k h r j) 0 e ≤ 5*2^k := by
  classical
  let z := max (h e.1) (h e.2) - min (h e.1) (h e.2)
  let s := min (h e.1) (h e.2)
  let T : Finset (Label w) := univ.filter fun j => onRoute k h r j e.1 ∧ onRoute k h r j e.2
  have eq : ∑ j : Label w, charge h (onRoute k h r j) 0 e = T.card * z := by
    have const : T.card * z = ∑ _j ∈ T, z := by simp
    rw [const]
    unfold T
    rw [sum_filter]
    apply sum_congr rfl
    intro j _
    simp [charge,z]
  rw [eq]
  by_cases hz : z = 0
  · simp [hz]
  by_cases ht : T.Nonempty
  · let f := fun j : Label w => j.2.val
    obtain ⟨a,ha,hmin⟩ := T.exists_min_image f ht
    obtain ⟨b,hb,hmax⟩ := T.exists_max_image f ht
    have mem {j} (hj : j ∈ T) : onRoute k h r j e.1 ∧ onRoute k h r j e.2 :=
      (mem_filter.mp hj).2
    have hcard : T.card ≤ (Icc (f a) (f b)).card := by
      apply card_le_card_of_injOn f (fun j hj => mem_Icc.mpr ⟨hmin j hj,hmax j hj⟩)
      intro i hi j hj heq
      have hi' := (mem hi).1
      have hj' := (mem hj).1
      unfold onRoute at hi' hj'
      unfold f at heq
      rw [heq] at hi'
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext heq)
    rw [Nat.card_Icc] at hcard
    have hd := hmin b hb
    have hsum : disp k (f a) (s+z) + disp k (f b) s =
        disp k (f b) (s+z) + disp k (f a) s := by
      have ⟨h1,h2⟩ := mem ha
      have ⟨h3,h4⟩ := mem hb
      unfold onRoute at h1 h2 h3 h4
      unfold f s z
      rcases le_total (h e.1) (h e.2) with hl|hl
      · rw [min_eq_left hl,max_eq_right hl,Nat.add_sub_of_le hl]; omega
      · rw [min_eq_right hl,max_eq_left hl,Nat.add_sub_of_le hl]; omega
    have hg := gap k s z _ _ (by omega) hd (recover _ _ _ _ _ hd hsum)
    have hwidth : T.card + f a ≤ f b + 1 := by omega
    have hz' : z ≤ 2^k := by unfold z; have := hh e.1; have := hh e.2; omega
    linarith only [hg,hd,hz',Nat.mul_le_mul_right z hwidth]
  · simp [not_nonempty_iff_eq_empty.mp ht]
end BH
#print axioms BH.load_bound
