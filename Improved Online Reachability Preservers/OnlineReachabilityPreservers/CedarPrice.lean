import OnlineReachabilityPreservers.CedarRectangle

/-! Combine the new family with the lattice and moment estimates on logarithmic coordinates. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Cedar
open Finset
local notation "Before" => SourceAudit.BeforeIn
open Comparison Real
noncomputable section
variable {x y z : ℝ} {n p B : ℕ}

def lower (X Y : ℝ) :=
  max X (max (2/3*X + 1/2*Y) (max (1/4*X+Y) (floorLog X Y)))

def upper (x y : ℝ) :=
  max (max x y) (max (3/4*x + 1/2*y) (5983/10000*x + 14017/20000*y))

def price (x y : ℝ) := upper x y - lower (max x y) (min x y)

theorem estimate (hn : 0 < n) (hp : 0 < p) (full : FullMaximum n p 4 B) :
    lower (max (log n) (log p)) (min (log n) (log p)) ≤ log (7077888*(B:ℝ)) := by
  have n0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have p0 : 0 < (p:ℝ) := by exact_mod_cast hp
  have eq : max (log n) (log p) = log (max (n:ℝ) p) ∧
      min (log n) (log p) = log (min (n:ℝ) p) := by
    rcases le_total (n:ℝ) p with e|e
    · simp [max_eq_right e,min_eq_left e,max_eq_right (log_le_log n0 e),min_eq_left (log_le_log n0 e)]
    simp [max_eq_left e,min_eq_right e,max_eq_left (log_le_log p0 e),min_eq_right (log_le_log p0 e)]
  rw [lower,eq.1,eq.2]
  have X := n0.trans_le (le_max_left (n:ℝ) p)
  have Y := lt_min n0 p0
  have base : log (max (n:ℝ) p) ≤ log (7077888*(B:ℝ)) := by
    have h : max (n:ℝ) p ≤ B := by exact_mod_cast full.dense hn hp
    exact log_le_log X (by linarith)
  have edge (good : ¬ (2 ≤ n ∧ p ≤ n^2)) :
      2/3*log (max (n:ℝ) p)+1/2*log (min (n:ℝ) p) ≤ log (7077888*(B:ℝ)) ∧
      1/4*log (max (n:ℝ) p)+log (min (n:ℝ) p) ≤ log (7077888*(B:ℝ)) := by
    have d : (min (n:ℝ) p)^2 ≤ max (n:ℝ) p := by
      have a : n^2 ≤ p := by
        by_cases e : 2 ≤ n
        · exact le_of_not_ge (fun h => good ⟨e,h⟩)
        have : n=1 := by omega
        rw [this,one_pow];exact hp
      exact (pow_le_pow_left₀ Y.le (min_le_left ..) 2).trans (le_max_of_le_right (by exact_mod_cast a))
    have e := log_le_log (by positivity) d
    rw [log_pow] at e
    have := log_nonneg (show 1 ≤ max (n:ℝ) p from le_max_of_le_left (by exact_mod_cast hn))
    push_cast at e
    exact ⟨by linarith,by linarith⟩

  refine max_le base (max_le ?_ (max_le ?_ (floor_bound hn hp full))) <;>
    by_cases good : 2 ≤ n ∧ p ≤ n^2
  · have bound := (Band.lower good.1 hp good.2 (by decide : 4 ≤ 4) (fun _ => rfl) full).1
    have d := log_le_log (by positivity) bound
    rw [log_mul (by positivity) (by positivity),log_rpow X,log_rpow Y] at d
    exact d
  · exact (edge good).1
  · have bound := (Band.lower good.1 hp good.2 (by decide : 4 ≤ 4) (fun _ => rfl) full).2
    have d := log_le_log (by positivity) bound
    rw [log_mul (by positivity) Y.ne',log_rpow X] at d
    norm_num [Band.slope] at d
    exact d
  · exact (edge good).2

theorem left (hy : 0 ≤ y) (le : y ≤ x) :
    price x y ≤ 402/4375*x := by
  unfold price upper lower floorLog
  rw [max_eq_left le,min_eq_right le,sub_le_iff_le_add]
  generalize h : max x (max (2/3*x+1/2*y) (max (1/4*x+y) (min (3/10*x+y) (x+y/8)))) = z
  have base := le_max_left x (max (2/3*x+1/2*y) (max (1/4*x+y) (min (3/10*x+y) (x+y/8))))
  rw [h] at base
  have sides := le_max_right x (max (2/3*x+1/2*y) (max (1/4*x+y) (min (3/10*x+y) (x+y/8))))
  rw [h,max_le_iff,max_le_iff,min_le_iff] at sides
  rcases sides with ⟨a,b,c|c⟩ <;> apply max_le <;> first | linarith | apply max_le <;> linarith

theorem right (hy : 0 ≤ y) (le : y ≤ x) :
    price y x ≤ 2983/28000*x := by
  unfold price upper lower floorLog
  rw [max_eq_right le,min_eq_left le,sub_le_iff_le_add]
  generalize h : max x (max (2/3*x+1/2*y) (max (1/4*x+y) (min (3/10*x+y) (x+y/8)))) = z
  have base := le_max_left x (max (2/3*x+1/2*y) (max (1/4*x+y) (min (3/10*x+y) (x+y/8))))
  rw [h] at base
  have sides := le_max_right x (max (2/3*x+1/2*y) (max (1/4*x+y) (min (3/10*x+y) (x+y/8))))
  rw [h,max_le_iff,max_le_iff,min_le_iff] at sides
  rcases sides with ⟨a,b,c|c⟩ <;> apply max_le <;> first | linarith | apply max_le <;> linarith

theorem values : price 10 8 = 2949/5000 ∧ price 8 10 = 7949/10000 ∧
    price 7 6 = 402/625 ∧ price 6 7 = 2983/4000 := by
  norm_num [price,upper,lower,floorLog,max_def,min_def]

end

end OnlineReachabilityPreservers.Cedar
