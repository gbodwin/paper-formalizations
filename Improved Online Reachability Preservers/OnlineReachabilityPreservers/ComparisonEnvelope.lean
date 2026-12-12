import OnlineReachabilityPreservers.CascadeFull
import OnlineReachabilityPreservers.PowerProjection
import OnlineReachabilityPreservers.ExtremalCopyBounds
import OnlineReachabilityPreservers.UnbalancedBridgeExtrema

/-! Isolate the comparison in printed Lemma 39 from regularization.
The two maxima need not use the same convention for repetitions. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p k v q H B T : ℕ}

abbrev Family (n p : ℕ) := Fin p → List (Fin n)

def mass (rows : Family n p) : ℕ := ∑ i, (rows i).length

def LiteralHalf (k : ℕ) (rows : Family n p) : Prop :=
  Function.Injective rows ∧ (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧ HalfBridgeFree (Before rows) k

def HalfMaximum (n p k H : ℕ) : Prop :=
  (∃ rows : Family n p, LiteralHalf k rows ∧ mass rows = H) ∧
  ∀ rows : Family n p, LiteralHalf k rows → mass rows ≤ H

def FullMaximum (n p k B : ℕ) : Prop :=
  (∃ rows : Family n p, (∀ i, (rows i).Nodup) ∧ BridgeFree (Before rows) k ∧ mass rows = B) ∧
  ∀ rows : Family n p, (∀ i, (rows i).Nodup) → BridgeFree (Before rows) k → mass rows ≤ B

def Witness (n p k T : ℕ) : Prop :=
  ∃ v ≤ n, ∃ q ≤ p, ∃ rows : Family v q, Function.Injective rows ∧
    (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧ BridgeFree (Before rows) k ∧
    listOutputAverageCaps rows ∧ mass rows = T

theorem half_exists (hp : 0 < p) (feasible : ∃ rows : Family n p, LiteralHalf k rows) :
    ∃ H, HalfMaximum n p k H ∧ n ≤ H ∧ p ≤ H := by
  obtain ⟨rows,inj,ok,free,maximal,dense,long⟩ :=
    localOrderDistinctExtremal_isDense (k := k) true hp feasible
  exact ⟨_,⟨⟨rows,⟨inj,ok,free⟩,rfl⟩,fun x h => maximal x h.1 h.2.1 h.2.2⟩,dense,long⟩

theorem full_exists (hn : 0 < n) (hp : 0 < p) (k : ℕ) :
    ∃ B, FullMaximum n p k B ∧ n ≤ B ∧ p ≤ B := by
  obtain ⟨rows,nd,free,maximal,dense,long⟩ := localOrderExtremal_isDense n p k false hn hp
  exact ⟨_,⟨⟨rows,nd,free,rfl⟩,maximal⟩,dense,long⟩

theorem FullMaximum.bound (top : FullMaximum n p k B) (vn : v ≤ n) (qp : q ≤ p)
    (rows : Family v q) (nd : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) k) :
    mass rows ≤ B := by
  obtain ⟨out,simple,ok,eq⟩ := exists_disjoint_copies_with_budgets (t := 1)
    (k := k) (half := false) rows nd free (by simpa using vn : 1*v ≤ n) (by simpa using qp : 1*q ≤ p)
  rw [one_mul] at eq
  exact eq.ge.trans (top.2 out simple ok)

theorem Witness.bound (wit : Witness n p k T) (top : FullMaximum n p k B) : T ≤ B := by
  obtain ⟨v,vn,q,qp,rows,_,ok,free,_,rfl⟩ := wit
  exact top.bound vn qp rows (fun i => (ok i).2) free

theorem FullMaximum.cut (top : FullMaximum n p k B) (le : T ≤ B) :
    ∃ out : Family n p, (∀ i, (out i).Nodup) ∧ BridgeFree (Before out) k ∧ mass out = T := by
  obtain ⟨rows,ss,free,rfl⟩ := top.1
  obtain ⟨S,sub,card⟩ := exists_subset_card_eq (le.trans_eq (pieceIncidences_card ss univ).symm)
  obtain ⟨part,nd,ok,total⟩ := power_restrict_incidences (half := false) (k := k) rows ss free S sub
  obtain ⟨out,simple,allowed,eq⟩ := exists_disjoint_copies_with_budgets (t := 1) part nd ok
    (by simpa using card_le_univ (S.image Prod.snd) : 1*(S.image Prod.snd).card ≤ n)
    (by simpa using card_le_univ (S.image Prod.fst) : 1*(S.image Prod.fst).card ≤ p)
  rw [one_mul,total,card] at eq
  exact ⟨out,simple,allowed,eq⟩

/-- With the two maxima taken independently, the smaller one is attainable
up to a factor depending on the cutoff alone. No comparison is assumed. -/
theorem envelope (hn : 0 < n) (hp : 0 < p) (two : 2 ≤ k)
    (half : HalfMaximum n p k H) (full : FullMaximum n p k B) :
    ∃ T, Witness n p k T ∧ T ≤ min H B ∧ min H B ≤ 18 * fullFixedCutoffLoss k * T := by
  obtain ⟨rows,ok,rfl⟩ := half.1
  obtain ⟨_,other,dense,long⟩ := half_exists hp ⟨rows,ok⟩
  obtain ⟨halfRows,valid,rfl⟩ := other.1
  obtain ⟨_,otherFull,large,tall⟩ := full_exists hn hp k
  obtain ⟨fullRows,ss,free,rfl⟩ := otherFull.1
  let L := min (mass rows) B
  have vn : n ≤ L := le_min (dense.trans (half.2 _ valid)) (large.trans (full.2 _ ss free))
  have qp : p ≤ L := le_min (long.trans (half.2 _ valid)) (tall.trans (full.2 _ ss free))
  have cap := distinctPathCount_le_square rows ok.1 (fun i => (ok.2.1 i).1)
    (fun i => (ok.2.1 i).2) two ok.2.2
  obtain ⟨part,nd,all,total⟩ := full.cut (T := L) (min_le_right ..)
  obtain ⟨v,vn',q,qp',out,inj,ne,simple,good,keep,under,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_budget (half := false) (k := k)
      (retention := fullFixedCutoffLoss k) two hn hp vn qp cap (by
        have result := regularization_list_output_average_full_fixed_cutoff
          part nd all ((hn.trans_le vn).trans_eq total.symm)
        unfold mass at total
        rwa [total] at result)
  exact ⟨_,⟨v,vn',q,qp',out,inj,fun i => ⟨ne i,simple i⟩,good,caps,rfl⟩,under,keep⟩

end OnlineReachabilityPreservers.Comparison
