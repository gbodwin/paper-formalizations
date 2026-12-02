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
/-- The rounded width meets the lower cap and fits the target mass. -/
theorem frozenLowerWidth_bounds {M budget : ℕ} (positive : 0<budget) (dense : 8*budget≤M) :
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

private theorem frozen_full_of_moment_modulus_at_rank {n p M cutoff q rank : ℕ}
    (hn : 0<n) (hp : 0<p) (two : 2≤rank) (denseV : 8*n≤M) (denseP : 8*p≤M)
    (rankEnough : min (min cutoff (frozenLowerWidth M p)) (frozenLowerWidth M n)≤rank)
    (modulusRoom : max (frozenLowerWidth M n) (frozenLowerWidth M p)≤q)
    (coprime : ∀ gap : ℕ, 0<gap → gap<frozenLowerWidth M n → Nat.Coprime gap q)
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
  have dPos : 0<degree := by change 2≤degree at dTwo; omega
  have wPos : 0<width := by change 2≤width at wTwo; omega
  have qPos : 0<q := wPos.trans_le ((le_max_right _ _).trans modulusRoom)
  obtain ⟨rows,distinct,valid,free,_,degreeExact,_⟩ :=
    moment_rectangular_full_rows_of_coprime_differences q rank two wTwo
      ((le_max_right degree width).trans modulusRoom) ((le_max_left degree width).trans modulusRoom) coprime
  have massFit : width*(degree*q^(rank-1))≤M :=
    (Nat.mul_le_mul_left width room.2).trans upperI
  exact frozen_of_compatible_regular_path_block rows distinct (fun i => ⟨(valid i).1,(valid i).2.1⟩)
    (free cutoff rankEnough) (fun i => (valid i).2.2) degreeExact
    (by positivity) (by positivity) wPos room.1 room.2 massFit lowerV lowerI
    (upperV.trans (by omega)) (upperI.trans (by omega))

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
  refine frozen_full_of_moment_modulus_at_rank hn hp two denseV denseP rankEnough fieldRoom ?_ room
  intro gap positive small
  have prime : Nat.Prime q := Fact.out
  exact (Nat.coprime_of_lt_prime positive.ne' (small.trans_le ((le_max_left _ _).trans fieldRoom)) prime).symm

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

/-- A specified modulus with coprime slope differences suffices for
the same original-average guarantees as a prime field. -/
theorem exists_frozen_full_of_moment_modulus {n p M cutoff q : ℕ}
    (hn : 0<n) (hp : 0<p) (two : 2≤cutoff) (denseV : 8*n≤M) (denseP : 8*p≤M)
    (modulusRoom : max (frozenLowerWidth M n) (frozenLowerWidth M p)≤q)
    (coprime : ∀ gap : ℕ, 0<gap → gap<frozenLowerWidth M n → Nat.Coprime gap q)
    (room : let degree := frozenLowerWidth M n
            let width := frozenLowerWidth M p
            let rank := min (min cutoff width) degree
            let scale := q^(rank-1)
            width*scale≤n ∧ degree*scale≤p) :
    ∃ v≤n, ∃ t≤p, ∃ clean : Fin t → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ BridgeFree (Before clean) cutoff ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean :=
  frozen_full_of_moment_modulus_at_rank
    hn hp (le_min (le_min two (frozenLowerWidth_bounds hp denseP).1) (frozenLowerWidth_bounds hn denseV).1)
    denseV denseP le_rfl modulusRoom coprime room

/-- One full-free witness excludes every bridge size when the block
at the smaller of the two lower widths fits both budgets. -/
theorem exists_frozen_full_all_of_moment_modulus {n p M q : ℕ}
    (hn : 0<n) (hp : 0<p) (denseV : 8*n≤M) (denseP : 8*p≤M)
    (modulusRoom : max (frozenLowerWidth M n) (frozenLowerWidth M p)≤q)
    (coprime : ∀ gap : ℕ, 0<gap → gap<frozenLowerWidth M n → Nat.Coprime gap q)
    (room : let degree := frozenLowerWidth M n
            let width := frozenLowerWidth M p
            let scale := q^(min width degree-1)
            width*scale≤n ∧ degree*scale≤p) :
    ∃ v≤n, ∃ t≤p, ∃ clean : Fin t → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧
      (∀ d, IsEmpty (Bridge (Before clean) d)) ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  let width := frozenLowerWidth M p
  let degree := frozenLowerWidth M n
  have two : 2≤min width degree :=
    le_min (frozenLowerWidth_bounds hp denseP).1 (frozenLowerWidth_bounds hn denseV).1
  have enough : min (min (min n p) width) degree≤min width degree :=
    min_le_min (min_le_right _ _) le_rfl
  obtain ⟨v,vFit,t,tFit,clean,distinct,valid,free,kept,upper,caps⟩ :=
    frozen_full_of_moment_modulus_at_rank hn hp two denseV denseP enough modulusRoom coprime room
  exact ⟨v,vFit,t,tFit,clean,distinct,valid,bridgeFree_all_of_cutoff_ge_min free (min_le_min vFit tFit),
    kept,upper,caps⟩

/-- For degree at least two, bound the modulus by Bertrand's estimate or by the first
integer at least the larger width congruent to one modulo the factorial. -/
def momentModulusBound (degree width : ℕ) : ℕ :=
  let D := max degree width
  let f := (degree-1).factorial
  min (2*D) (f*((D-2)/f+1)+1)

/-- A suitable modulus can be chosen either prime or congruent to one
modulo the factorial of the largest positive slope difference. -/
theorem exists_moment_modulus (degree width : ℕ) (two : 2≤degree) :
    let D := max degree width
    ∃ q, D≤q ∧ q≤momentModulusBound degree width ∧
      ∀ gap : ℕ, 0<gap → gap<degree → Nat.Coprime gap q := by
  let D := max degree width
  let f := (degree-1).factorial
  let t := (D-2)/f
  let candidate := f*(t+1)+1
  have twoD : 2≤D := two.trans (le_max_left _ _)
  change ∃ q, D≤q ∧ q≤min (2*D) candidate ∧
    ∀ gap : ℕ, 0<gap → gap<degree → Nat.Coprime gap q
  by_cases primeBound : 2*D≤candidate
  · obtain ⟨q,prime,above,fits⟩ := Nat.exists_prime_lt_and_le_two_mul D (by omega)
    refine ⟨q,above.le,by rwa [min_eq_left primeBound],?_⟩
    intro gap positive small
    exact (Nat.coprime_of_lt_prime positive.ne' ((small.trans_le (le_max_left _ _)).trans above) prime).symm
  · have fPos : 0<f := Nat.factorial_pos _
    have lower : D-2 < f*(t+1) := Nat.lt_mul_div_succ _ fPos
    refine ⟨candidate,by dsimp only [candidate]; omega,by rw [min_eq_right (le_of_not_ge primeBound)],?_⟩
    intro gap positive small
    have divides : gap ∣ f := Nat.dvd_factorial positive (by omega)
    have whole : Nat.Coprime (f*(t+1)) candidate :=
      Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    exact Nat.Coprime.coprime_dvd_left (dvd_mul_of_dvd_left divides _) whole

/-- Choose a modulus within the prime or factorial bound and fit its
block at the rank for the specified cutoff. -/
theorem exists_frozen_full_of_coprime_moment_room {n p M cutoff : ℕ}
    (hn : 0<n) (hp : 0<p) (two : 2≤cutoff) (denseV : 8*n≤M) (denseP : 8*p≤M)
    (room : let degree := frozenLowerWidth M n
            let width := frozenLowerWidth M p
            let scale := (momentModulusBound degree width)^(min (min cutoff width) degree-1)
            width*scale≤n ∧ degree*scale≤p) :
    ∃ v≤n, ∃ t≤p, ∃ clean : Fin t → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ BridgeFree (Before clean) cutoff ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  let degree := frozenLowerWidth M n
  let width := frozenLowerWidth M p
  obtain ⟨q,within,bound,coprime⟩ := exists_moment_modulus degree width (frozenLowerWidth_bounds hn denseV).1
  have scale := Nat.pow_le_pow_left bound (min (min cutoff width) degree-1)
  exact exists_frozen_full_of_moment_modulus hn hp two denseV denseP within coprime
    ⟨(Nat.mul_le_mul_left width scale).trans room.1, (Nat.mul_le_mul_left degree scale).trans room.2⟩

/-- Use the tighter of the prime and factorial modulus bounds to
obtain one full-free witness at every bridge size. -/
theorem exists_frozen_full_all_of_coprime_moment_room {n p M : ℕ}
    (hn : 0<n) (hp : 0<p) (denseV : 8*n≤M) (denseP : 8*p≤M)
    (room : let degree := frozenLowerWidth M n
            let width := frozenLowerWidth M p
            let scale := (momentModulusBound degree width)^(min width degree-1)
            width*scale≤n ∧ degree*scale≤p) :
    ∃ v≤n, ∃ t≤p, ∃ clean : Fin t → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧
      (∀ d, IsEmpty (Bridge (Before clean) d)) ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  let degree := frozenLowerWidth M n
  let width := frozenLowerWidth M p
  obtain ⟨q,within,bound,coprime⟩ := exists_moment_modulus degree width (frozenLowerWidth_bounds hn denseV).1
  have scale := Nat.pow_le_pow_left bound (min width degree-1)
  exact exists_frozen_full_all_of_moment_modulus hn hp denseV denseP within coprime
    ⟨(Nat.mul_le_mul_left width scale).trans room.1, (Nat.mul_le_mul_left degree scale).trans room.2⟩

private theorem frozen_full_of_prime_power_moment_at_rank {n p M cutoff b extension rank : ℕ}
    [Fact (Nat.Prime b)] (positive : 0<extension)
    (hn : 0<n) (hp : 0<p) (two : 2≤rank) (denseV : 8*n≤M) (denseP : 8*p≤M)
    (rankEnough : min (min cutoff (frozenLowerWidth M p)) (frozenLowerWidth M n)≤rank)
    (layerRoom : frozenLowerWidth M p≤extension*(b-1)+1)
    (slopeRoom : frozenLowerWidth M n≤b^extension)
    (room : let degree := frozenLowerWidth M n
            let width := frozenLowerWidth M p
            let scale := (b^extension)^(rank-1)
            width*scale≤n ∧ degree*scale≤p) :
    ∃ v≤n, ∃ t≤p, ∃ clean : Fin t → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ BridgeFree (Before clean) cutoff ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  let degree := frozenLowerWidth M n
  let width := frozenLowerWidth M p
  obtain ⟨dTwo,lowerV,upperV⟩ := frozenLowerWidth_bounds hn denseV
  obtain ⟨wTwo,lowerI,upperI⟩ := frozenLowerWidth_bounds hp denseP
  have dPos : 0<degree := by change 2≤degree at dTwo; omega
  have wPos : 0<width := by change 2≤width at wTwo; omega
  have qPos : 0<b^extension := dPos.trans_le slopeRoom
  obtain ⟨rows,distinct,valid,free,_,degreeExact,_⟩ :=
    moment_rectangular_full_rows_of_prime_power b extension rank positive two wTwo layerRoom slopeRoom
  have massFit : width*(degree*(b^extension)^(rank-1))≤M :=
    (Nat.mul_le_mul_left width room.2).trans upperI
  exact frozen_of_compatible_regular_path_block rows distinct (fun i => ⟨(valid i).1,(valid i).2.1⟩)
    (free cutoff rankEnough) (fun i => (valid i).2.2) degreeExact
    (by positivity) (by positivity) wPos room.1 room.2 massFit lowerV lowerI
    (upperV.trans (by omega)) (upperI.trans (by omega))

/-- Use prime-power moment rows when the lower length cap fits the
basis layer encoding and the degree cap fits the number of slopes. -/
theorem exists_frozen_full_of_prime_power_moment {n p M cutoff b extension : ℕ}
    [Fact (Nat.Prime b)] (positive : 0<extension)
    (hn : 0<n) (hp : 0<p) (two : 2≤cutoff) (denseV : 8*n≤M) (denseP : 8*p≤M)
    (layerRoom : frozenLowerWidth M p≤extension*(b-1)+1)
    (slopeRoom : frozenLowerWidth M n≤b^extension)
    (room : let degree := frozenLowerWidth M n
            let width := frozenLowerWidth M p
            let rank := min (min cutoff width) degree
            let scale := (b^extension)^(rank-1)
            width*scale≤n ∧ degree*scale≤p) :
    ∃ v≤n, ∃ t≤p, ∃ clean : Fin t → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ BridgeFree (Before clean) cutoff ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean :=
  frozen_full_of_prime_power_moment_at_rank positive
    hn hp (le_min (le_min two (frozenLowerWidth_bounds hp denseP).1) (frozenLowerWidth_bounds hn denseV).1)
    denseV denseP le_rfl layerRoom slopeRoom room

/-- The same construction excludes full bridges at every size when the
cutoff-independent rank fits. -/
theorem exists_frozen_full_all_of_prime_power_moment {n p M b extension : ℕ}
    [Fact (Nat.Prime b)] (positive : 0<extension)
    (hn : 0<n) (hp : 0<p) (denseV : 8*n≤M) (denseP : 8*p≤M)
    (layerRoom : frozenLowerWidth M p≤extension*(b-1)+1)
    (slopeRoom : frozenLowerWidth M n≤b^extension)
    (room : let degree := frozenLowerWidth M n
            let width := frozenLowerWidth M p
            let scale := (b^extension)^(min width degree-1)
            width*scale≤n ∧ degree*scale≤p) :
    ∃ v≤n, ∃ t≤p, ∃ clean : Fin t → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧
      (∀ d, IsEmpty (Bridge (Before clean) d)) ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  let width := frozenLowerWidth M p
  let degree := frozenLowerWidth M n
  have two : 2≤min width degree :=
    le_min (frozenLowerWidth_bounds hp denseP).1 (frozenLowerWidth_bounds hn denseV).1
  have enough : min (min (min n p) width) degree≤min width degree :=
    min_le_min (min_le_right _ _) le_rfl
  obtain ⟨v,vFit,t,tFit,clean,distinct,valid,free,kept,upper,caps⟩ :=
    frozen_full_of_prime_power_moment_at_rank positive hn hp two denseV denseP enough layerRoom slopeRoom room
  exact ⟨v,vFit,t,tFit,clean,distinct,valid,bridgeFree_all_of_cutoff_ge_min free (min_le_min vFit tFit),
    kept,upper,caps⟩

/-- With a prime modulus larger than width times squared degree, two
slope coordinates suffice to give a frozen witness at every cutoff. -/
theorem exists_frozen_full_all_of_prime_quadratic_moment {n p M q : ℕ} [Fact (Nat.Prime q)]
    (hn : 0<n) (hp : 0<p) (denseV : 8*n≤M) (denseP : 8*p≤M)
    (modulusRoom : frozenLowerWidth M p*(frozenLowerWidth M n)^2 < q)
    (room : frozenLowerWidth M p*q^2≤n ∧ frozenLowerWidth M n*q^2≤p) :
    ∃ v≤n, ∃ t≤p, ∃ clean : Fin t → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧
      (∀ d, IsEmpty (Bridge (Before clean) d)) ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  let degree := frozenLowerWidth M n
  let width := frozenLowerWidth M p
  obtain ⟨dTwo,lowerV,upperV⟩ := frozenLowerWidth_bounds hn denseV
  obtain ⟨wTwo,lowerI,upperI⟩ := frozenLowerWidth_bounds hp denseP
  have dPos : 0<degree := zero_lt_two.trans_le dTwo
  have wPos : 0<width := zero_lt_two.trans_le wTwo
  have qPos : 0<q := (Fact.out : Nat.Prime q).pos
  obtain ⟨rows,distinct,valid,allFree,_,degreeExact,_⟩ :=
    prime_quadratic_moment_rows_all_free q wTwo dPos modulusRoom
  have massFit : width*(degree*q^2)≤M := (Nat.mul_le_mul_left width room.2).trans upperI
  have free : BridgeFree (Before rows) (min n p) := fun d _ => allFree d
  obtain ⟨v,vFit,t,tFit,clean,cleanDistinct,cleanValid,cleanFree,retained,upper,caps⟩ :=
    frozen_of_compatible_regular_path_block rows distinct
      (fun i => ⟨(valid i).1,(valid i).2.1⟩) free (fun i => (valid i).2.2) degreeExact
      (by positivity) (by positivity) wPos room.1 room.2 massFit lowerV lowerI
      (upperV.trans (by omega)) (upperI.trans (by omega))
  exact ⟨v,vFit,t,tFit,clean,cleanDistinct,cleanValid,
    bridgeFree_all_of_cutoff_ge_min cleanFree (min_le_min vFit tFit),retained,upper,caps⟩

/-- Bertrand's postulate gives polynomial budget tests for the
fixed-rank construction with original-average caps at every cutoff. -/
theorem exists_frozen_full_all_of_quadratic_moment_room {n p M : ℕ}
    (hn : 0<n) (hp : 0<p) (denseV : 8*n≤M) (denseP : 8*p≤M)
    (room : let degree := frozenLowerWidth M n
            let width := frozenLowerWidth M p
            let scale := (2*(width*degree^2))^2
            width*scale≤n ∧ degree*scale≤p) :
    ∃ v≤n, ∃ t≤p, ∃ clean : Fin t → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧
      (∀ d, IsEmpty (Bridge (Before clean) d)) ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  let degree := frozenLowerWidth M n
  let width := frozenLowerWidth M p
  let bound := width*degree^2
  have dPos : 0<degree := zero_lt_two.trans_le (frozenLowerWidth_bounds hn denseV).1
  have wPos : 0<width := zero_lt_two.trans_le (frozenLowerWidth_bounds hp denseP).1
  have boundPos : 0<bound := by dsimp [bound]; positivity
  obtain ⟨q,prime,lt,upper⟩ := Nat.exists_prime_lt_and_le_two_mul bound boundPos.ne'
  let : Fact (Nat.Prime q) := ⟨prime⟩
  have scale := Nat.pow_le_pow_left upper 2
  exact exists_frozen_full_all_of_prime_quadratic_moment hn hp denseV denseP lt
    ⟨(Nat.mul_le_mul_left width scale).trans room.1,(Nat.mul_le_mul_left degree scale).trans room.2⟩

/-- One packed moment coordinate gives all-size full exclusion at the
original caps. The dimension fit uses the explicit integer modulus
`1 + w*(d+(w*d+1)*d^2)` with no primality condition. -/
theorem exists_frozen_full_all_of_packed_quadratic_room {n p M : ℕ}
    (hn : 0<n) (hp : 0<p) (denseV : 8*n≤M) (denseP : 8*p≤M)
    (room : let d := frozenLowerWidth M n
            let w := frozenLowerWidth M p
            let q := w*(d+(w*d+1)*d^2)+1
            w*q≤n ∧ d*q≤p) :
    ∃ v≤n, ∃ t≤p, ∃ clean : Fin t → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧
      (∀ d, IsEmpty (Bridge (Before clean) d)) ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  let degree := frozenLowerWidth M n
  let width := frozenLowerWidth M p
  let q := width*(degree+(width*degree+1)*degree^2)+1
  obtain ⟨dTwo,lowerV,upperV⟩ := frozenLowerWidth_bounds hn denseV
  obtain ⟨wTwo,lowerI,upperI⟩ := frozenLowerWidth_bounds hp denseP
  have dPos : 0<degree := zero_lt_two.trans_le dTwo
  have wPos : 0<width := zero_lt_two.trans_le wTwo
  have qPos : 0<q := Nat.succ_pos _
  obtain ⟨rows,distinct,valid,allFree,_,degreeExact,_⟩ :=
    packed_quadratic_rows_all_free q (slopes := degree) wTwo (Nat.lt_succ_self _)
  have massFit : width*(degree*q)≤M := (Nat.mul_le_mul_left width room.2).trans upperI
  have free : BridgeFree (Before rows) (min n p) := fun d _ => allFree d
  obtain ⟨v,vFit,t,tFit,clean,cleanDistinct,cleanValid,cleanFree,retained,upper,caps⟩ :=
    frozen_of_compatible_regular_path_block rows distinct
      (fun i => ⟨(valid i).1,(valid i).2.1⟩) free (fun i => (valid i).2.2) degreeExact
      (by positivity) (by positivity) wPos room.1 room.2 massFit lowerV lowerI
      (upperV.trans (by omega)) (upperI.trans (by omega))
  exact ⟨v,vFit,t,tFit,clean,cleanDistinct,cleanValid,
    bridgeFree_all_of_cutoff_ge_min cleanFree (min_le_min vFit tFit),retained,upper,caps⟩

private theorem frozenLowerWidth_mul_eight_le_three {M b : ℕ} (dense : 8*b ≤ M) :
    (8*b)*frozenLowerWidth M b ≤ 3*M := by
  unfold frozenLowerWidth
  have floor := Nat.div_mul_le_self (M-1) (4*b)
  calc
    _ = 2*(((M-1)/(4*b))*(4*b))+8*b := by ring
    _ ≤ 3*M := by omega

private theorem packedQuadraticModulus_le_twice_main {w d : ℕ} (wide : 2 ≤ w) (degree : 2 ≤ d) :
    w*(d+(w*d+1)*d^2)+1 ≤ 2*w^2*d^3 := by
  have a : 4 ≤ w*d := Nat.mul_le_mul wide degree
  have b : 8 ≤ w*d^2 := Nat.mul_le_mul wide (Nat.pow_le_pow_left degree 2)
  have c : 32 ≤ w^2*d^3 :=
    Nat.mul_le_mul (Nat.pow_le_pow_left wide 2) (Nat.pow_le_pow_left degree 3)
  have layerSq : 4*(w*d^2) ≤ w^2*d^3 :=
    (Nat.mul_le_mul_right (w*d^2) a).trans_eq (by ring)
  have layer : 8*(w*d) ≤ w^2*d^3 :=
    (Nat.mul_le_mul_right (w*d) b).trans_eq (by ring)
  have expand : w*(d+(w*d+1)*d^2)+1 = w^2*d^3+w*d^2+w*d+1 := by ring
  rw [expand,Nat.mul_assoc 2]
  omega

/-- The one-coordinate test applies when the starting mass is
at most a fixed constant times the `n^(2/3) p^(1/2)` scale. -/
theorem exists_frozen_full_all_of_packed_density {n p M : ℕ}
    (hn : 0<n) (hp : 0<p) (denseV : 8*n≤M) (denseP : 8*p≤M)
    (density : M^6 ≤ 128*n^4*p^3) :
    ∃ v≤n, ∃ t≤p, ∃ clean : Fin t → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧
      (∀ d, IsEmpty (Bridge (Before clean) d)) ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  let w := frozenLowerWidth M p
  let d := frozenLowerWidth M n
  let q := w*(d+(w*d+1)*d^2)+1
  have upper : q ≤ 2*w^2*d^3 :=
    packedQuadraticModulus_le_twice_main (frozenLowerWidth_bounds hp denseP).1
      (frozenLowerWidth_bounds hn denseV).1
  have capW : (8*p)*w ≤ 3*M := frozenLowerWidth_mul_eight_le_three denseP
  have capD : (8*n)*d ≤ 3*M := frozenLowerWidth_mul_eight_le_three denseV
  have cap (a b : ℕ) (combined : a+b=6) :
      (w^a*d^b)*((8*p)^a*(8*n)^b) ≤ 3^6*M^6 := by
    calc
      _ = ((8*p)*w)^a*((8*n)*d)^b := by simp only [mul_pow]; ring
      _ ≤ (3*M)^a*(3*M)^b :=
        Nat.mul_le_mul (Nat.pow_le_pow_left capW _) (Nat.pow_le_pow_left capD _)
      _ = _ := by rw [← pow_add,combined,mul_pow]
  have budget : 2*(3^6*M^6) ≤ 8^6*(n^4*p^3) := calc
    _ = (2*3^6)*M^6 := by ring
    _ ≤ (2*3^6)*(128*n^4*p^3) := Nat.mul_le_mul_left _ density
    _ ≤ _ := by
      rw [show (2*3^6)*(128*n^4*p^3) = (2*3^6*128)*(n^4*p^3) by ring]
      exact Nat.mul_le_mul_right _ (by decide)
  apply exists_frozen_full_all_of_packed_quadratic_room hn hp denseV denseP
  change w*q ≤ n ∧ d*q ≤ p
  constructor
  · apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<(8*p)^3*(8*n)^3)
    calc
      _ ≤ (w*(2*w^2*d^3))*((8*p)^3*(8*n)^3) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ upper)
      _ = 2*((w^3*d^3)*((8*p)^3*(8*n)^3)) := by ring
      _ ≤ 2*(3^6*M^6) := Nat.mul_le_mul_left _ (cap 3 3 rfl)
      _ ≤ 8^6*(n^4*p^3) := budget
      _ = _ := by ring
  · apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<(8*p)^2*(8*n)^4)
    calc
      _ ≤ (d*(2*w^2*d^3))*((8*p)^2*(8*n)^4) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ upper)
      _ = 2*((w^2*d^4)*((8*p)^2*(8*n)^4)) := by ring
      _ ≤ 2*(3^6*M^6) := Nat.mul_le_mul_left _ (cap 2 4 rfl)
      _ ≤ 8^6*(n^4*p^3) := budget
      _ = _ := by ring

end OnlineReachabilityPreservers
