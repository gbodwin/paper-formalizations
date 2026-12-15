import OnlineReachabilityPreservers.ZoneGlintForcing

/-! Strictness on the path-heavy constraint comes from taking a finite iteration. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.FourFrontier
open Comparison Real
local notation "Before" => SourceAudit.BeforeIn
noncomputable section
variable {x y z a b : ℝ} {n p B : ℕ}
open Filter Topology
variable {α : ℝ}

def Root (α : ℝ) := α ∈ Set.Ioo (7/10 : ℝ) (701/1000) ∧ onlineCubic α = 0

theorem approach (root : Root α) {v : ℝ} (lt : v < α) :
    ∃ i : ℕ, 14017/20000 ≤ onlineSecondExponent (i+1) ∧
      onlineSecondExponent (i+1) ≤ 701/1000 ∧ v < onlineSecondExponent (i+1) := by
  obtain ⟨j,_,_,low,_⟩ := Band.iteration
  obtain ⟨mono,below,_,lim,_⟩ := theorem38_exponent_limits root.1 root.2
  obtain ⟨k,hk⟩ := (lim.eventually (Ioi_mem_nhds lt)).exists
  let i := max j k
  exact ⟨i,low.trans (mono.monotone ((le_max_left j k).trans (Nat.le_succ _))),
    ((below _).2.trans root.1.2).le,
    lt_trans (show v < onlineSecondExponent k from hk) (mono (Nat.lt_succ_of_le (le_max_right ..)))⟩

theorem iterations (root : Root α) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∃ i, PaysAt (onlineSecondExponent (i+1)) a b) ↔
      1/4 ≤ 3*a+2*b ∧ boundary α < 3*a+4*b := by
  constructor
  · rintro ⟨i,q⟩
    obtain ⟨c,d⟩ := force q
    have h := ((theorem38_exponent_limits root.1 root.2).2.1 (i+1)).2
    exact ⟨c,lt_of_lt_of_le (by unfold boundary;linarith) d⟩
  rintro ⟨c,d⟩
  unfold boundary at d
  obtain ⟨i,lo,hi,gt⟩ := approach root (show (9/5-(3*a+4*b))/2 < α by linarith)
  refine ⟨i,0,?_⟩
  intro n p hn hp _ z u
  rw [add_zero]
  exact apply_terms (log_nonneg (by exact_mod_cast hn)) (log_nonneg (by exact_mod_cast hp))
    u lo hi ha hb ⟨c,by unfold boundary;linarith⟩

theorem larger (root : Root α) :
    (∃ i, UniformAt (onlineSecondExponent (i+1)) b) ↔ boundary α/4 < b := by
  constructor
  · rintro ⟨i,q⟩
    have h := ((theorem38_exponent_limits root.1 root.2).2.1 (i+1)).2
    exact lt_of_lt_of_le (by unfold boundary;linarith) (force_max q)
  intro d
  unfold boundary at d
  obtain ⟨i,lo,hi,gt⟩ := approach root (show (9/5-4*b)/2 < α by linarith)
  refine ⟨i,0,?_⟩
  intro n p hn hp _ z u
  rw [add_zero]
  have hx := log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ n)
  have hy := log_nonneg (by exact_mod_cast hp : (1:ℝ) ≤ p)
  exact (maximum_power hx hy u lo hi).trans (add_le_add_left
    (mul_le_mul_of_nonneg_right (by unfold boundary;linarith) (hx.trans (le_max_left ..))) _)

end
end OnlineReachabilityPreservers.FourFrontier
