import OnlineReachabilityPreservers.SeparatorWeight

/-! Minimize a failure after weighting both the extremal mass and the
number of available vertices and paths. The charges remain within a
constant factor of the unweighted comparison. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Separator
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p v q k C M B : ℕ}

def fails (k C N : ℕ) : Prop :=
  ∃ n p B, n+p = N ∧ 0 < n ∧ 0 < p ∧ FullMaximum n p k B ∧
    ∃ rows : Family n p, (∀ i, (rows i).Nodup) ∧ HalfBridgeFree (Before rows) k ∧
      2*(C : ℚ)*(B + slots N) < weight (mass rows)

structure Minimum (n p k C M B : ℕ) : Prop where
  full : FullMaximum n p k B
  bad : 2*(C : ℚ)*(B + slots (n+p)) < weight M
  smaller : ∀ m < n+p, ¬ fails k C m

theorem first_failure (no : ¬ Ratio k (10*C)) : ∃ N, fails k C N := by
  unfold Ratio at no
  push Not at no
  obtain ⟨n,p,B,hn,hp,top,rows,ss,legal,high⟩ := no
  have le := top.dense hn hp
  refine ⟨n+p,n,p,B,rfl,hn,hp,top,rows,ss,legal,?_⟩
  have bound : n+p ≤ 2*B := by omega
  have le' : ((n+p : ℕ) : ℚ) ≤ 2*B := by exact_mod_cast bound
  have gt : 10*(C : ℚ)*B < mass rows := by exact_mod_cast high
  calc
    _ ≤ 2*(C : ℚ)*((B : ℚ)+2*(2*B)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [(bounds (n+p)).2.2.2]
    _ = 10*(C : ℚ)*B := by ring
    _ < _ := gt.trans_le (bounds _).1

theorem minimizing (no : ¬ Ratio k (10*C)) :
    ∃ n p B, 0 < n ∧ 0 < p ∧
      ∃ rows : Family n p, (∀ i, (rows i).Nodup) ∧ HalfBridgeFree (Before rows) k ∧
        (∀ other : Family n p, (∀ i, (other i).Nodup) → HalfBridgeFree (Before other) k →
          mass other ≤ mass rows) ∧ Minimum n p k C (mass rows) B := by
  classical
  have h := first_failure no
  obtain ⟨n,p,B,eq,hn,hp,full,f,s,l,bad⟩ := Nat.find_spec h
  rw [← eq] at bad
  obtain ⟨rows,ss,legal,top,_,_⟩ := localOrderExtremal_isDense n p k true hn hp
  exact ⟨n,p,B,hn,hp,rows,ss,legal,top,full,bad.trans_le (mono (top f s l)),
    fun m lt => Nat.find_min h (lt.trans_eq eq)⟩

namespace Minimum
variable (h : Minimum n p k C M B)
include h

theorem high : C*(B+n+p) < M := by
  have b : 2*(C : ℚ)*(B+n+p) < 2*M := by
    refine lt_of_le_of_lt ?_ (h.bad.trans_le (bounds M).2.1)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have eq := (bounds (n+p)).2.2.1
    push_cast at eq
    linarith
  have a : (C : ℚ)*(B+n+p) < M := by linarith
  exact_mod_cast a

theorem smaller_full (hv : 0 < v) (hq : 0 < q) (small : v+q < n+p)
    (part : Family v q) (ss : ∀ i, (part i).Nodup) (ok : HalfBridgeFree (Before part) k) :
    ∃ out : Family v q, (∀ i, (out i).Nodup) ∧ BridgeFree (Before out) k ∧
      weight (mass part) ≤ 2*(C : ℚ)*(mass out + slots (v+q)) := by
  obtain ⟨b,top,_,_⟩ := full_exists hv hq k
  obtain ⟨out,nd,free,rfl⟩ := top.1
  refine ⟨out,nd,free,le_of_not_gt fun gt =>
    h.smaller _ small ⟨v,q,_,rfl,hv,hq,top,part,ss,ok,gt⟩⟩

end Minimum
end OnlineReachabilityPreservers.Comparison.Separator
