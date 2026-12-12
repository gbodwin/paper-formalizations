import OnlineReachabilityPreservers.ComparisonCriterion

/-! Normalize the comparison by charging one unit for each budget slot.
A least failure then gives strict inequalities even for all smaller pairs
of budgets and arbitrary numbers of disjoint copies. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p k C B : ℕ}

def LargerThan (k C total : ℕ) : Prop :=
  ∃ n p B, n+p = total ∧ 0 < n ∧ 0 < p ∧ FullMaximum n p k B ∧
    ∃ rows : Family n p, (∀ i, (rows i).Nodup) ∧ HalfBridgeFree (Before rows) k ∧
      C*(B+n+p) < mass rows

/-- All smaller occupied supports, even if replicated, lose strictly
more than C per spare slot. The rows on those supports can be arbitrary. -/
def StrictDrop (n p k C M : ℕ) : Prop :=
  ∀ ⦃v q t : ℕ⦄, 0 < v → 0 < q → v+q < n+p → t*v ≤ n → t*q ≤ p →
    ∀ part : Family v q, (∀ i, (part i).Nodup) → HalfBridgeFree (Before part) k →
      t * mass part + C*((n-t*v)+(p-t*q)) < M

theorem descend (full : FullMaximum n p k B) {M : ℕ} (bad : C*(B+n+p) < M)
    (small : ∀ m < n+p, ¬ LargerThan k C m) : StrictDrop n p k C M := by
  intro v q t hv hq less nv pq part ss legal
  obtain ⟨b,localFull,_,_⟩ := full_exists hv hq k
  have upper : mass part ≤ C * (b + v + q) := by
    by_contra! h
    exact small _ less ⟨v,q,b,rfl,hv,hq,localFull,part,ss,legal,h⟩
  obtain ⟨paths,nd,allowed,rfl⟩ := localFull.1
  obtain ⟨out,simple,ok,total⟩ := exists_disjoint_copies_with_budgets
    (half := false) (k := k) paths nd allowed nv pq
  have paid : t*mass paths ≤ B := total.ge.trans (full.2 out simple ok)
  refine lt_of_le_of_lt ?_ bad
  calc
    _ ≤ t * (C * (mass paths + v + q)) + C * ((n-t*v)+(p-t*q)) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left t upper) _
    _ = C * (t*mass paths + t*v + t*q + (n-t*v) + (p-t*q)) := by ring
    _ ≤ C*(B+n+p) := Nat.mul_le_mul_left _ (by omega)

theorem failure (no : ¬ Ratio k (3*C)) : ∃ total, LargerThan k C total := by
  unfold Ratio at no
  push Not at no
  obtain ⟨n,p,B,hn,hp,full,rows,ss,ok,fail⟩ := no
  have dense := full.dense hn hp
  refine ⟨n+p,n,p,B,rfl,hn,hp,full,rows,ss,ok,lt_of_le_of_lt ?_ fail⟩
  rw [show 3*C*B = C*(3*B) by ring]
  exact Nat.mul_le_mul_left _ (by omega)

/-- When comparison fails at factor 3C, an indexed half maximizer has
the strict drop property and fails even the comparison augmented by
both linear terms. -/
theorem extremal_failure (no : ¬ Ratio k (3*C)) :
    ∃ n p B, 0 < n ∧ 0 < p ∧ FullMaximum n p k B ∧
      ∃ rows : Family n p, (∀ i, (rows i).Nodup) ∧ HalfBridgeFree (Before rows) k ∧
        (∀ other : Family n p, (∀ i, (other i).Nodup) → HalfBridgeFree (Before other) k →
          mass other ≤ mass rows) ∧
        C*(B+n+p) < mass rows ∧ StrictDrop n p k C (mass rows) := by
  classical
  have existsBad := failure no
  obtain ⟨n,p,B,eq,hn,hp,full,f,ss,legal,bad⟩ := Nat.find_spec existsBad
  obtain ⟨rows,nd,free,top,_,_⟩ := localOrderExtremal_isDense n p k true hn hp
  have high : C*(B+n+p) < mass rows := bad.trans_le (top f ss legal)
  exact ⟨n,p,B,hn,hp,full,rows,nd,free,top,high,
    descend full high (fun m lt => Nat.find_min existsBad (lt.trans_eq eq))⟩

end OnlineReachabilityPreservers.Comparison
