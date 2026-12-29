import Net
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Find

namespace PathDiscrepancy.Grid.Dyadic.Net
open Finset

def pref (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => pref f n + f n

/-- Nonnegative pointwise differences cannot cancel along a shared interval. -/
theorem agree {f g : ℕ → ℕ} (inc : ∀ i, f i ≤ g i) (s z : ℕ) :
    pref f (s+z) + pref g s ≤ pref g (s+z) + pref f s ∧
    (pref f (s+z) + pref g s = pref g (s+z) + pref f s →
      ∀ i, s ≤ i → i < s+z → f i = g i) := by
  induction z with
  | zero => simp [Nat.add_comm]; intros; omega
  | succ z ih =>
    obtain ⟨le,eq⟩ := ih
    rw [← Nat.add_assoc,pref,pref]
    have step := inc (s+z)
    refine ⟨by omega,?_⟩
    intro h i hi lt
    by_cases l : i = s+z
    · subst i; omega
    exact eq (by omega) i hi (by omega)

def line (d j i : ℕ) := rise (2^d) (rev d i) j

theorem bound {T : Finset ℕ} {dir : ℕ → ℕ} {d s z u t : ℕ}
    (inj : Set.InjOn dir T) (size : d = u+t) (len : 2^t ≤ z)
    (common : ∀ a ∈ T, ∀ b ∈ T,
      pref (line d (dir a)) (s+z) + pref (line d (dir b)) s =
      pref (line d (dir b)) (s+z) + pref (line d (dir a)) s) :
    T.card ≤ 2*2^u-1 := by
  rcases T.eq_empty_or_nonempty with emp|ne
  · simp [emp]
  obtain ⟨a,ha,lo⟩ := exists_min_image T dir ne
  rw [← card_range (2*2^u-1)]
  apply card_le_card_of_injOn (fun b => dir b - dir a)
  · intro b hb
    have same := (agree (f := line d (dir a)) (g := line d (dir b))
      (fun i => mono _ _ (lo b hb)) s z).2 (common a ha b hb)
    have short := narrow (a := dir a) (b := dir b) size len same
    have h := lo b hb
    exact mem_range.mpr (by dsimp; omega)
  · intro b hb c hc h
    have x := lo b hb
    have y := lo c hc
    dsimp at h
    exact inj hb hc (by omega)

/-- For z ≥ q no two directions survive. Otherwise z times their count is at most 4q. -/
theorem spread {T : Finset ℕ} {dir : ℕ → ℕ} {d s z : ℕ}
    (inj : Set.InjOn dir T)
    (common : ∀ a ∈ T, ∀ b ∈ T,
      pref (line d (dir a)) (s+z) + pref (line d (dir b)) s =
      pref (line d (dir b)) (s+z) + pref (line d (dir a)) s) :
    z * T.card ≤ max (4*2^d) z := by
  by_cases large : 2^d ≤ z
  · have one : T.card ≤ 1 := bound (u:=0) inj (by simp) large common
    apply le_trans _ (le_max_right _ _)
    exact (Nat.mul_le_mul_left z one).trans_eq (Nat.mul_one _)
  by_cases zero : z = 0
  · simp [zero]
  have ex : ∃ j : ℕ, z < 2^j := ⟨d,by omega⟩
  let j := Nat.find ex
  have top : z < 2^j := Nat.find_spec ex
  have le : j ≤ d := Nat.find_min' ex (by omega)
  have jp : 0 < j := by
    by_contra! h
    rw [show j=0 by omega,pow_zero] at top
    omega
  let t := j-1
  have low : 2^t ≤ z := le_of_not_gt (Nat.find_min ex (show t < j by dsimp [t]; omega))
  have high : z ≤ 2^t*2 := by
    rw [show j=t+1 by dsimp [t]; omega,pow_succ] at top
    exact top.le
  have eq : d = (d-t)+t := by dsimp [t]; omega
  have cols := bound inj eq low common
  apply le_trans _ (le_max_left _ _)
  calc
    _ ≤ (2^t*2) * (2*2^(d-t)) := Nat.mul_le_mul high (cols.trans (Nat.sub_le _ _))
    _ = 4*(2^(d-t)*2^t) := by ring
    _ = 4*2^d := by rw [← pow_add,← eq]

end PathDiscrepancy.Grid.Dyadic.Net
