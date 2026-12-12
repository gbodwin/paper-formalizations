import OnlineReachabilityPreservers.SeparatorComparison

/-! A finite comparison can be tested using no larger combined budget.
A failure produces a short maximizer with a strict cut inequality. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Separator
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p k C B N : ℕ}

/-- The bound is on the sum of the two budgets. A different pair may witness it. -/
def Barrier (k C N : ℕ) : Prop :=
  ∃ v q b, v+q ≤ N ∧ 0 < v ∧ 0 < q ∧ FullMaximum v q k b ∧
    ∃ rows : Family v q, LiteralHalf k rows ∧
      (∀ other : Family v q, (∀ i, (other i).Nodup) → HalfBridgeFree (Before other) k →
        mass other ≤ mass rows) ∧
      (C+3)*(b+v+q) < mass rows ∧ ExpansionAt (C+3) rows ∧ Short rows

theorem barrier_of_gap (two : 2 ≤ k) (hn : 0 < n) (hp : 0 < p)
    (full : FullMaximum n p k B) (rows : Family n p)
    (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) k)
    (gap : 10*(C+3)*B < mass rows) : Barrier k C (n+p) := by
  classical
  let c := C+3
  have large : fails k c (n+p) := by
    refine ⟨n,p,B,rfl,hn,hp,full,rows,ss,free,?_⟩
    have le := full.dense hn hp
    have le' : ((n+p : ℕ) : ℚ) ≤ 2*B := by
      exact_mod_cast (show n+p ≤ 2*B by omega)
    have gt : 10*(c : ℚ)*B < mass rows := by exact_mod_cast gap
    calc
      _ ≤ 2*(c : ℚ)*((B : ℚ)+2*(2*B)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith [(bounds (n+p)).2.2.2]
      _ = 10*(c : ℚ)*B := by ring
      _ < _ := gt.trans_le (bounds _).1
  have existsBad : ∃ m, fails k c m := ⟨_,large⟩
  obtain ⟨v,q,b,eq,hv,hq,best,f,nd,ok,bad⟩ := Nat.find_spec existsBad
  rw [← eq] at bad
  obtain ⟨w,ws,wf,top,_,_⟩ := localOrderExtremal_isDense v q k true hv hq
  have h : Minimum v q k c (mass w) b :=
    ⟨best,bad.trans_le (mono (top f nd ok)),fun m lt => Nat.find_min existsBad (lt.trans_eq eq)⟩
  have high : c*(v+q) < mass w := lt_of_le_of_lt (Nat.mul_le_mul_left c (by omega)) h.high
  have long := (h.drop.expansion ws wf high).length ws
  have injective := nontrivial_halfFree_paths_injective ws
    (fun i => by have := long i; unfold c at this; omega) two wf
  have exp := h.cut ws wf
  exact ⟨v,q,b,eq.le.trans (Nat.find_min' existsBad large),hv,hq,best,w,
    ⟨injective,fun i => ⟨List.length_pos_iff.mp (by have := long i; omega),ws i⟩,wf⟩,
    top,h.high,exp,exp.short ws⟩

theorem Barrier.excludes (h : Barrier k C N) : ¬ ShortTest k C := by
  obtain ⟨v,q,b,_,hv,hq,full,rows,lit,top,high,_,short⟩ := h
  exact fun test => high.not_ge ((test hv hq full rows lit top short).trans
    (Nat.mul_le_mul (by omega) (by omega)))

end OnlineReachabilityPreservers.Comparison.Separator
