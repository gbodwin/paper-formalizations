import PathDiscrepancy.Keys
import PathDiscrepancy.Spectrum
import PathDiscrepancy.Counting
import PathDiscrepancy.SplitCost
namespace PathDiscrepancy.HalfMass
open Finset Ordered
variable {X V : Type*}

theorem mod_two (S : Finset X) (c : X → Bool) :
    (∑ x ∈ S, sign (c x)) % 2 = (S.card : ℤ) % 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S fresh ih =>
    rw [sum_insert fresh,card_insert_of_notMem fresh,Nat.cast_add,Nat.cast_one]
    cases c x <;> simp [sign] at ih ⊢ <;> omega

theorem one [DecidableEq X] {S U : Finset X} (sub : S ⊆ U) (odd : S.card % 2 = 1)
    (c : X → Bool) : 1 ≤ (linearAnswer U S c).natAbs^2 := by
  rw [linearAnswer_eq,inter_eq_right.mpr sub]
  have h := mod_two S c
  have pos : 0 < (∑ x ∈ S, sign (c x)).natAbs := by omega
  exact Nat.pow_pos pos

theorem parity {a : V → V → Prop} {x y : V} {p : List V} (side : V → Bool)
    (bip : ∀ i j, a i j → side i ≠ side j) (path : route a x y p) :
    (pairs p).length+1=p.length ∧
    (pairs p).length%2 = if side x = side y then 0 else 1 := by
  induction p using List.twoStepInduction generalizing x with
  | nil => simp [route] at path
  | singleton u =>
    have ex : u = x := Option.some.inj path.1
    have ey : u = y := Option.some.inj path.2.1
    simp [pairs,← ex,← ey]
  | cons_cons u v t _ ih =>
    have ex : u = x := Option.some.inj path.1
    subst x
    obtain ⟨uv,rest⟩ := List.isChain_cons_cons.mp path.2.2
    have ne := bip u v uv
    obtain ⟨len,bit⟩ := ih v (x := v) ⟨rfl,by simpa using path.2.1,rest⟩
    rw [pairs,List.length_cons,List.length_cons (a := u)]
    refine ⟨by omega,?_⟩
    cases e : side u <;> cases f : side v <;> cases g : side y <;>
      simp [e,f,g] at ne bit ⊢ <;> omega

variable [Fintype V]
def Big [DecidableEq X] (row : V × V → Finset X) :=
  ∀ U, (∀ i, row i ⊆ U) → ∀ c : X → Bool,
    (univ : Finset (V × V)).card ≤ 2 * RMS.squares univ row U c

theorem half [DecidableEq X] (flip : V ≃ V) (row : V × V → Finset X)
    (odd : ∀ x y, (row (x,y)).card % 2 ≠ (row (x,flip y)).card % 2) :
    Big row := by
  intro U inside c
  let d : V × V ≃ V × V := Equiv.prodCongr (Equiv.refl _) flip
  let f := fun i => (linearAnswer U (row i) c).natAbs^2
  have le (i : V × V) : 1 ≤ f i + f (d i) := by
    rcases i with ⟨x,y⟩
    have h := odd x y
    by_cases k : (row (x,y)).card % 2 = 1
    · exact (one (inside (x,y)) k c).trans (Nat.le_add_right _ _)
    · exact (one (inside (x,flip y)) (by omega) c).trans (Nat.le_add_left _ _)
  have eq : ∑ i, f (d i) = ∑ i, f i := Fintype.sum_equiv d _ _ (fun _ => rfl)
  have ans := sum_le_sum (s := univ) (fun i _ => le i)
  rw [sum_add_distrib,eq,← two_mul] at ans
  simp only [sum_const,smul_eq_mul,mul_one] at ans
  exact ans

variable [DecidableEq V]
def Mass (T : V → V → List V) :=
  Big (fun p : V × V => (T p.1 p.2).toFinset) ∧
  Big (fun p : V × V => Edges.row (T p.1 p.2)) ∧
  Big (fun p : V × V => (pairs (T p.1 p.2)).toFinset)

theorem balanced {a : V → V → Prop} (side : V → Bool)
    (bip : ∀ i j, a i j → side i ≠ side j)
    (flip : V ≃ V) (opp : ∀ x, side x ≠ side (flip x))
    (T : V → V → List V) (paths : ∀ x y, route a x y (T x y))
    (simple : ∀ x y, (T x y).Nodup) : Mass T := by
  have diff (x y : V) : (pairs (T x y)).length % 2 ≠ (pairs (T x (flip y))).length % 2 := by
    rw [(parity side bip (paths x y)).2,(parity side bip (paths x (flip y))).2]
    have ne := opp y
    cases e : side x <;> cases f : side y <;> cases g : side (flip y) <;> simp [f,g] at ne ⊢
  refine ⟨half flip _ ?_,half flip _ ?_,half flip _ ?_⟩
  · intro x y
    simp only [List.toFinset_card_of_nodup (simple _ _)]
    have := diff x y
    have a1 := (parity side bip (paths x y)).1
    have b1 := (parity side bip (paths x (flip y))).1
    omega
  · intro x y
    simp only [Edges.row,List.toFinset_card_of_nodup (Edges.simple (simple _ _))]
    simpa only [Edges.edges,List.length_map] using diff x y
  · intro x y
    simpa only [List.toFinset_card_of_nodup (pairs_nodup (simple _ _))] using diff x y
end PathDiscrepancy.HalfMass
