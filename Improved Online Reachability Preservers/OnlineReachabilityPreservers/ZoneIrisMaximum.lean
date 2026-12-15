import OnlineReachabilityPreservers.ZoneIrisRate

/-! The indexed and feasible distinct maxima at half cutoff eight. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.EightRanks
open Finset Detour
open SevenRanks (Base Test Last score score_ge Saved apart)
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows kept : Fin p → List (Fin n)}
  {P A B C D E R S : Fin p} {x y z u v w t : Fin n}

open SevenRanks (root near_min)
open Comparison RowBand WindowRange
variable {r : ℕ}

theorem clean (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 8)
    (positive : 0 < mass rows) (pr : 0 < r) (near : Tail.Near n p r) :
    Clean n p 8 (mass rows) (constant * root r) :=
  Tail.raise (aspect ss free positive pr near) (rate le_rfl)

theorem literal (valid : LiteralHalf 8 rows) (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows)
    (pr : 0 < r) (near : Tail.Near n p r) :
    Output n p 8 (mass rows) (18*(constant * root r)) := by
  obtain ⟨v,hv,l,hl,out,inj,ne,nd,free,low,high,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention
      (half:=true) (k:=8) (retention:=constant * root r) rows valid.1 (fun i => (valid.2.1 i).1)
      (fun i => (valid.2.1 i).2) valid.2.2 (by decide) hn hp dense
      (fun _ => clean (fun i => (valid.2.1 i).2) valid.2.2 (hn.trans_le dense) pr near)
  exact ⟨v,hv,l,hl,out,⟨inj,fun i => ⟨ne i,nd i⟩,free⟩,low,high,caps⟩

theorem indexed_maximum (hn : 0 < n) (hp : 0 < p) (pr : 0 < r) (near : Tail.Near n p r) :
    ∃ rows : Family n p, (∀ i, (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 8 ∧
      (∀ other : Family n p, (∀ i, (other i).Nodup) → HalfBridgeFree (Before other) 8 →
        mass other ≤ mass rows) ∧ Clean n p 8 (mass rows) (constant * root r) := by
  obtain ⟨rows,ss,ok,top,dense,_⟩ := localOrderExtremal_isDense n p 8 true hn hp
  exact ⟨rows,ss,ok,top,clean ss ok (hn.trans_le dense) pr near⟩

theorem maximum (hn : 0 < n) (hp : 0 < p) (feasible : ∃ rows : Family n p, LiteralHalf 8 rows)
    (pr : 0 < r) (near : Tail.Near n p r) :
    ∃ H, HalfMaximum n p 8 H ∧ Output n p 8 H (18*(constant * root r)) := by
  obtain ⟨H,top,dense,_⟩ := half_exists hp feasible
  obtain ⟨rows,valid,eq⟩ := top.1
  subst H
  exact ⟨_,top,literal valid hn hp dense pr near⟩

theorem unrestricted (hn : 0 < n) (hp : 0 < p)
    (feasible : ∃ rows : Family n p, LiteralHalf 8 rows) :
    ∃ H, HalfMaximum n p 8 H ∧ Output n p 8 H (18*(constant * root (min n p))) :=
  maximum hn hp feasible (lt_min hn hp) (near_min hn hp)

end OnlineReachabilityPreservers.EightRanks
