import PairFour.Cover
open Finset
namespace WA.Exec.Demand
open Four (remaining remain_iff)
variable {V : Type} [LinearOrder V] [Fintype V] {N : Network V} {P : Finset (V × V)}
  {q : ℕ}
local notation "n" => Fintype.card V

def roots (N : Network V) (P : Finset (V × V)) (q : ℕ) : Proposal V :=
  (scan (3*q^2) (far N q) 5 P,
    scan (6*q^3) (fun p => (order N q p).lhs) 5 P ∪ scan (6*q^3) (fun p => (order N q p).rhs) 5 P)

def fallback (N : Network V) (P : Finset (V × V)) (q : ℕ) := trial N P q (roots N P q)

theorem fallback_spec (N : Network V) (hn : 0 < n) (_pos : 0 < #P) (hq : 0 < q) (hp : #P ≤ q^7) :
    let H := fallback N P q
    H ⊆ N.E ∧ #H ≤ 57663*n*q^2 ∧ 128*#(remaining N P H) ≤ #P := by
  let D := far N q
  let L := fun p => (order N q p).lhs
  let M := fun p => (order N q p).rhs
  let R := roots N P q
  obtain ⟨sd,bd⟩ := scan_spec hn (3*q^2) D 5 P
  obtain ⟨sl,bl⟩ := scan_spec hn (6*q^3) L 5 P
  obtain ⟨sr,br⟩ := scan_spec hn (6*q^3) M 5 P
  have size : #R.2 ≤ 240*q^3 :=
    (card_union_le ..).trans ((Nat.add_le_add sl sr).trans (by omega))
  have cost : #R.2^2*(n/q^4) ≤ 57600*(n*q^2) := by
    calc
      _ ≤ (240*q^3)^2*(n/q^4) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left size 2)
      _ = 57600*((q^4*(n/q^4))*q^2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_div_le ..))
  have incl := trial_sub N hp R
  refine ⟨incl,(trial_size N hp R).trans ?_,?_⟩
  · exact (Nat.add_le_add (Nat.mul_le_mul_right _ sd)
      (Nat.add_le_add le_rfl cost)).trans (by apply le_of_eq; ring)
  have sub : remaining N P (fallback N P q) ⊆ misses P (3*q^2) D 5 ∪
      (misses P (6*q^3) L 5 ∪ misses P (6*q^3) M 5) := by
    intro p h
    obtain ⟨mem,bad⟩ := (remain_iff incl).mp h
    rcases alternatives N hq mem with ok|⟨sz,long⟩|⟨cl,cr,hit⟩
    · exact (bad (ok R)).elim
    · have miss : Disjoint R.1 (D p) := by
        by_contra e
        exact bad (long R e)
      exact mem_union_left _ (mem_filter.mpr ⟨mem,sz,miss⟩)
    apply mem_union_right
    by_cases a : Disjoint R.2 (L p)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem,cl,a.mono_left subset_union_left⟩)
    have b : Disjoint R.2 (M p) := by
      by_contra e
      exact bad (hit R a e)
    exact mem_union_right _ (mem_filter.mpr ⟨mem,cr,b.mono_left subset_union_right⟩)
  have le := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add le_rfl (card_union_le ..)))
  change 128*#(remaining N P (fallback N P q)) ≤ #P
  omega

end WA.Exec.Demand
