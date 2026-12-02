import Mathlib.NumberTheory.Bertrand
import OnlineReachabilityPreservers.PrimeMomentFullRows
import OnlineReachabilityPreservers.RepeatedRegularPaths

/-! Finite-cutoff cleaning with separate original degree and length targets. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- For positive `M` and `budget`, the smallest integer meeting the
original one-quarter lower cap. -/
def frozenLowerWidth (M budget : ℕ) : ℕ := (M-1)/(4*budget)+1

private theorem frozenLowerWidth_bounds {M budget : ℕ} (positive : 0<budget) (dense : 8*budget≤M) :
    let w := frozenLowerWidth M budget
    2≤w ∧ M≤4*w*budget ∧ w*budget≤M := by
  let s := (M-1)/(4*budget)
  let w := frozenLowerWidth M budget
  have divisor : 0<4*budget := by omega
  have one : 1≤s := (Nat.le_div_iff_mul_le divisor).mpr (by omega)
  have exactWidth : w=s+1 := rfl
  have lower : M-1 < (4*budget)*w := Nat.lt_mul_div_succ _ divisor
  have paid : 4*(s*budget)≤M-1 := calc
    _ = s*(4*budget) := by ring
    _ ≤ _ := Nat.div_mul_le_self _ _
  have upper : w*budget = s*budget+budget := by rw [exactWidth,Nat.add_mul,one_mul]
  change 2≤w ∧ M≤4*w*budget ∧ w*budget≤M
  refine ⟨by omega,?_,by omega⟩
  rw [show 4*w*budget=(4*budget)*w by ring]
  omega

private theorem frozen_full_of_prime_moment_block_at_rank {n p M cutoff q rank : ℕ} [Fact (Nat.Prime q)]
    (hn : 0<n) (hp : 0<p) (two : 2≤rank) (denseV : 8*n≤M) (denseP : 8*p≤M)
    (rankEnough : min (min cutoff (frozenLowerWidth M p)) (frozenLowerWidth M n)≤rank)
    (fieldRoom : max (frozenLowerWidth M n) (frozenLowerWidth M p)≤q)
    (room : let degree := frozenLowerWidth M n
            let width := frozenLowerWidth M p
            let scale := q^(rank-1)
            width*scale≤n ∧ degree*scale≤p) :
    ∃ v≤n, ∃ t≤p, ∃ clean : Fin t → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ BridgeFree (Before clean) cutoff ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  let degree := frozenLowerWidth M n
  let width := frozenLowerWidth M p
  obtain ⟨dTwo,lowerV,upperV⟩ := frozenLowerWidth_bounds hn denseV
  obtain ⟨wTwo,lowerI,upperI⟩ := frozenLowerWidth_bounds hp denseP
  have prime : Nat.Prime q := Fact.out
  have dPos : 0<degree := by change 2≤degree at dTwo; omega
  have wPos : 0<width := by change 2≤width at wTwo; omega
  have qPos := prime.pos
  obtain ⟨rows,distinct,valid,free,_,degreeExact,_⟩ :=
    prime_moment_rectangular_full_rows_with_slope_bound q rank two wTwo
      ((le_max_right degree width).trans fieldRoom) ((le_max_left degree width).trans fieldRoom)
  have massFit : width*(degree*q^(rank-1))≤M :=
    (Nat.mul_le_mul_left width room.2).trans upperI
  exact frozen_of_compatible_regular_path_block rows distinct (fun i => ⟨(valid i).1,(valid i).2.1⟩)
    (free cutoff rankEnough) (fun i => (valid i).2.2) degreeExact
    (by positivity) (by positivity) wPos room.1 room.2 massFit lowerV lowerI
    (upperV.trans (by omega)) (upperI.trans (by omega))

/-- Use a prime field to obtain a full-free witness with the original
degree and length caps. The chosen field must contain the two integer
lower widths, and one moment block must fit both budgets. -/
theorem exists_frozen_full_of_prime_moment_block {n p M cutoff q : ℕ} [Fact (Nat.Prime q)]
    (hn : 0<n) (hp : 0<p) (two : 2≤cutoff) (denseV : 8*n≤M) (denseP : 8*p≤M)
    (fieldRoom : max (frozenLowerWidth M n) (frozenLowerWidth M p)≤q)
    (room : let degree := frozenLowerWidth M n
            let width := frozenLowerWidth M p
            let scale := q^(min cutoff width-1)
            width*scale≤n ∧ degree*scale≤p) :
    ∃ v≤n, ∃ t≤p, ∃ clean : Fin t → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ BridgeFree (Before clean) cutoff ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean :=
  frozen_full_of_prime_moment_block_at_rank (rank := min cutoff (frozenLowerWidth M p))
    hn hp (le_min two (frozenLowerWidth_bounds hp denseP).1) denseV denseP (min_le_left _ _) fieldRoom room

private theorem frozen_full_of_prime_moment_room_at_rank {n p M cutoff rank : ℕ}
    (hn : 0<n) (hp : 0<p) (two : 2≤rank) (denseV : 8*n≤M) (denseP : 8*p≤M)
    (rankEnough : min (min cutoff (frozenLowerWidth M p)) (frozenLowerWidth M n)≤rank)
    (room : let degree := frozenLowerWidth M n
            let width := frozenLowerWidth M p
            let scale := (2*max degree width)^(rank-1)
            width*scale≤n ∧ degree*scale≤p) :
    ∃ v≤n, ∃ t≤p, ∃ clean : Fin t → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ BridgeFree (Before clean) cutoff ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  let degree := frozenLowerWidth M n
  let width := frozenLowerWidth M p
  let D := max degree width
  have positive : 0<D := (Nat.zero_lt_succ _ : 0<degree).trans_le (le_max_left _ _)
  obtain ⟨q,prime,near,fit⟩ := Nat.exists_prime_lt_and_le_two_mul D positive.ne'
  let : Fact (Nat.Prime q) := ⟨prime⟩
  have scale := Nat.pow_le_pow_left fit (rank-1)
  exact frozen_full_of_prime_moment_block_at_rank (q := q) hn hp two denseV denseP rankEnough near.le
    ⟨(Nat.mul_le_mul_left width scale).trans room.1, (Nat.mul_le_mul_left degree scale).trans room.2⟩

/-- A field order at most twice the larger integer lower width suffices.
This gives an explicit condition using only the budgets, target mass
and cutoff, and keeps at least one eighth of the original mass. -/
theorem exists_frozen_full_of_prime_moment_room {n p M cutoff : ℕ}
    (hn : 0<n) (hp : 0<p) (two : 2≤cutoff) (denseV : 8*n≤M) (denseP : 8*p≤M)
    (room : let degree := frozenLowerWidth M n
            let width := frozenLowerWidth M p
            let scale := (2*max degree width)^(min cutoff width-1)
            width*scale≤n ∧ degree*scale≤p) :
    ∃ v≤n, ∃ t≤p, ∃ clean : Fin t → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ BridgeFree (Before clean) cutoff ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean :=
  frozen_full_of_prime_moment_room_at_rank (rank := min cutoff (frozenLowerWidth M p))
    hn hp (le_min two (frozenLowerWidth_bounds hp denseP).1) denseV denseP (min_le_left _ _) room

/-- When the budgets fit the block at the chosen row length, one
witness excludes full bridges of every size. -/
theorem exists_frozen_full_all_of_prime_moment_room {n p M : ℕ}
    (hn : 0<n) (hp : 0<p) (denseV : 8*n≤M) (denseP : 8*p≤M)
    (room : let degree := frozenLowerWidth M n
            let width := frozenLowerWidth M p
            let scale := (2*max degree width)^(width-1)
            width*scale≤n ∧ degree*scale≤p) :
    ∃ v≤n, ∃ t≤p, ∃ clean : Fin t → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧
      (∀ d, IsEmpty (Bridge (Before clean) d)) ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  let width := frozenLowerWidth M p
  let cutoff := max width (min n p)
  have widthLe : width≤cutoff := le_max_left _ _
  have two : 2≤cutoff := (frozenLowerWidth_bounds hp denseP).1.trans widthLe
  obtain ⟨v,vFit,t,tFit,clean,distinct,valid,free,kept,upper,caps⟩ :=
    exists_frozen_full_of_prime_moment_room (cutoff := cutoff) hn hp two denseV denseP
      (by simpa only [min_eq_right (show frozenLowerWidth M p ≤ cutoff from widthLe)] using room)
  have all := bridgeFree_all_of_cutoff_ge_min free ((min_le_min vFit tFit).trans (le_max_right _ _))
  exact ⟨v,vFit,t,tFit,clean,distinct,valid,all,kept,upper,caps⟩

/-- The moment rank can use the smaller of the cutoff, chosen row
length and number of included slopes. The latter is also the chosen
vertex degree. -/
theorem exists_frozen_full_of_prime_moment_room_with_slope_bound {n p M cutoff : ℕ}
    (hn : 0<n) (hp : 0<p) (two : 2≤cutoff) (denseV : 8*n≤M) (denseP : 8*p≤M)
    (room : let degree := frozenLowerWidth M n
            let width := frozenLowerWidth M p
            let rank := min (min cutoff width) degree
            let scale := (2*max degree width)^(rank-1)
            width*scale≤n ∧ degree*scale≤p) :
    ∃ v≤n, ∃ t≤p, ∃ clean : Fin t → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ BridgeFree (Before clean) cutoff ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean :=
  frozen_full_of_prime_moment_room_at_rank
    hn hp (le_min (le_min two (frozenLowerWidth_bounds hp denseP).1) (frozenLowerWidth_bounds hn denseV).1)
    denseV denseP le_rfl room

/-- One witness excludes every full bridge once the two budgets fit
the moment rank given by the smaller rounded-up lower width. -/
theorem exists_frozen_full_all_of_prime_moment_room_with_slope_bound {n p M : ℕ}
    (hn : 0<n) (hp : 0<p) (denseV : 8*n≤M) (denseP : 8*p≤M)
    (room : let degree := frozenLowerWidth M n
            let width := frozenLowerWidth M p
            let scale := (2*max degree width)^(min width degree-1)
            width*scale≤n ∧ degree*scale≤p) :
    ∃ v≤n, ∃ t≤p, ∃ clean : Fin t → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧
      (∀ d, IsEmpty (Bridge (Before clean) d)) ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  let width := frozenLowerWidth M p
  let cutoff := max width (min n p)
  have widthLe : width≤cutoff := le_max_left _ _
  have two : 2≤cutoff := (frozenLowerWidth_bounds hp denseP).1.trans widthLe
  obtain ⟨v,vFit,t,tFit,clean,distinct,valid,free,kept,upper,caps⟩ :=
    exists_frozen_full_of_prime_moment_room_with_slope_bound (cutoff := cutoff) hn hp two denseV denseP
      (by simpa only [min_eq_right (show frozenLowerWidth M p ≤ cutoff from widthLe)] using room)
  have all := bridgeFree_all_of_cutoff_ge_min free ((min_le_min vFit tFit).trans (le_max_right _ _))
  exact ⟨v,vFit,t,tFit,clean,distinct,valid,all,kept,upper,caps⟩

end OnlineReachabilityPreservers
