import OnlineReachabilityPreservers.ZoneFrostRate

/-! Both maxima have an explicit bound uniform in the vertex budget. At ten this is square root loss, and at eleven through thirteen the fourth power is bounded by a constant times the cube of the logarithm. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.RankMesh
open Detour RowBand Comparison Finset
open TerminalSequence (depth)
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn
variable {n p a g T R M : ℕ} {rows : Family n p}

theorem indexed_maximum (pg : 0 < g) (fit : g*(g+1)+1 ≤ a+g+4) (lo : 0 < depth a)
    (hp : 2 ≤ p) (hr : 0 < R) :
    ∃ B, Bound a g R p B ∧ ∀ n, 0 < n → p^3 ≤ R^4*n^2 →
      ∃ rows : Family n p, (∀ i, (rows i).Nodup) ∧ HalfBridgeFree (Before rows) (a+g+4) ∧
        (∀ other : Family n p, (∀ i, (other i).Nodup) → HalfBridgeFree (Before other) (a+g+4) →
          mass other ≤ mass rows) ∧ Clean n p (a+g+4) (mass rows) B := by
  obtain ⟨T,ht,size,le⟩ := choose_scale a g R hp
  refine ⟨loss a g T R,(Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by decide : 0 < 18)) _).trans le,?_⟩
  intro n hn budget
  obtain ⟨rows,ss,ok,top,dense,_⟩ := localOrderExtremal_isDense n p (a+g+4) true hn (by omega)
  exact ⟨rows,ss,ok,top,indexed ss ok pg fit lo hn (by omega) (hn.trans_le dense)
    hr budget ht ((height_le ..).trans_lt size)⟩

theorem maximum (pg : 0 < g) (fit : g*(g+1)+1 ≤ a+g+4) (lo : 0 < depth a)
    (hp : 2 ≤ p) (hr : 0 < R) :
    ∃ B, Bound a g R p B ∧ ∀ n, 0 < n → p^3 ≤ R^4*n^2 →
      (∃ rows : Family n p, LiteralHalf (a+g+4) rows) →
      ∃ H, HalfMaximum n p (a+g+4) H ∧ WindowRange.Output n p (a+g+4) H B := by
  obtain ⟨T,ht,size,le⟩ := choose_scale a g R hp
  refine ⟨_,le,?_⟩
  intro n hn budget feasible
  obtain ⟨H,top,dense,_⟩ := half_exists (by omega : 0 < p) feasible
  obtain ⟨rows,good,eq⟩ := top.1
  subst H
  exact ⟨_,top,literal good pg fit lo hn (by omega) dense hr budget ht ((height_le ..).trans_lt size)⟩

theorem narrow (pg : 0 < g) (fit : g*(g+1)+1 ≤ a+g+4) (lo : 0 < depth a)
    (hp : 2 ≤ p) :
    ∃ B, Bound a g 1 p B ∧ ∀ n, 0 < n → p^3 ≤ n^2 →
      ∃ H, HalfMaximum n p (a+g+4) H ∧ WindowRange.Output n p (a+g+4) H B := by
  obtain ⟨B,le,all⟩ := maximum pg fit lo hp (by decide : 0 < 1)
  exact ⟨B,le,fun n hn budget =>
    all n hn (by simpa only [one_pow,one_mul] using budget) (NarrowBudget.feasible budget)⟩

/-- At eleven, twelve and thirteen the power on log p is three quarters. -/
theorem eleven_to_thirteen {k : ℕ} (low : 11 ≤ k) (high : k ≤ 13) (hp : 2 ≤ p) :
    ∃ B, B^4 ≤ (18*loss (if k = 11 then 5 else 6) (if k = 13 then 3 else 2) 2 1)^4 * (Nat.log 2 p)^3 ∧
      ∀ n, 0 < n → p^3 ≤ n^2 →
        ∃ H, HalfMaximum n p k H ∧ WindowRange.Output n p k H B := by
  interval_cases k
  · exact narrow (a:=5) (g:=2) (by decide) (by decide) (by decide) hp
  · exact narrow (a:=6) (g:=2) (by decide) (by decide) (by decide) hp
  · exact narrow (a:=6) (g:=3) (by decide) (by decide) (by decide) hp


theorem ten (hp : 2 ≤ p) :
    ∃ B, B^2 ≤ (18*loss 4 2 2 1)^2 * Nat.log 2 p ∧
      ∀ n, 0 < n → p^3 ≤ n^2 →
        ∃ H, HalfMaximum n p 10 H ∧ WindowRange.Output n p 10 H B := by
  obtain ⟨B,le,all⟩ := narrow (a:=4) (g:=2) (by decide) (by decide) (by decide) hp
  change B^2 ≤ (18*loss 4 2 2 1)^2 * (Nat.log 2 p)^1 at le
  rw [pow_one] at le
  exact ⟨B,le,all⟩

end OnlineReachabilityPreservers.RankMesh
