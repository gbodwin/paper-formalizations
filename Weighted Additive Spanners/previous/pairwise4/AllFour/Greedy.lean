import AllFour.Cover
open Finset
namespace WA.Exec.Four
variable {V : Type} [LinearOrder V] [Fintype V] {N : Network V} {P : Finset (V × V)}
  {q : ℕ}
local notation "n" => Fintype.card V

def roots (N : Network V) (P : Finset (V × V)) (q : ℕ) : Proposal V :=
  let T := targets N q
  (choose P (3*q^2) 1024 (fun p => (T p).far),
    choose P (q^3) 300 (fun p => (T p).lhs) ∪ choose P (q^3) 300 (fun p => (T p).rhs))

def fallback (N : Network V) (P : Finset (V × V)) (q : ℕ) := trial N q (roots N P q)

theorem fallback_spec (N : Network V) (hn : 0 < n) (pos : 0 < #P) (hq : 0 < q) (lo : n ≤ q^5) :
    let H := fallback N P q
    H ⊆ N.E ∧ #H ≤ 363073*n*q^2 ∧ 128*#(remaining N P H) ≤ #P := by
  let D := fun p => (targets N q p).far
  let L := fun p => (targets N q p).lhs
  let M := fun p => (targets N q p).rhs
  let R := roots N P q
  obtain ⟨sd,bd⟩ := choose_spec hn pos (3*q^2) 1024 D
  obtain ⟨sl,bl⟩ := choose_spec hn pos (q^3) 300 L
  obtain ⟨sr,br⟩ := choose_spec hn pos (q^3) 300 M
  have size : #R.2 ≤ 600*q^3 :=
    (card_union_le ..).trans ((Nat.add_le_add sl sr).trans (by omega))
  have cost : #R.2^2*(n/q^4) ≤ 360000*(n*q^2) := by
    calc
      _ ≤ (600*q^3)^2*(n/q^4) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left size 2)
      _ = 360000*((q^4*(n/q^4))*q^2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_div_le ..))
  have incl := trial_sub N q R
  refine ⟨incl,(trial_size N q R).trans ?_,?_⟩
  · exact (Nat.add_le_add (Nat.mul_le_mul_right _ sd)
      (Nat.add_le_add le_rfl cost)).trans (by apply le_of_eq; ring)
  have big (w : ℕ) (h : q^2 ≤ w) : n ≤ q^3*w :=
    lo.trans ((show q^5 = q^3*q^2 by ring).le.trans (Nat.mul_le_mul_left _ h))
  have sub : remaining N P (fallback N P q) ⊆ missed P (3*q^2) 1024 D ∪
      (missed P (q^3) 300 L ∪ missed P (q^3) 300 M) := by
    intro p h
    obtain ⟨mem,bad⟩ := (remain_iff incl).mp h
    rcases alternatives N hq p with ok|⟨sz,long⟩|⟨cl,cr,hit⟩
    · exact (bad (ok R)).elim
    · have miss : Disjoint R.1 (D p) := by
        by_contra e
        exact bad (long R e)
      exact mem_union_left _ (mem_filter.mpr ⟨mem,sz,miss⟩)
    apply mem_union_right
    by_cases a : Disjoint R.2 (L p)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem,big _ cl,a.mono_left subset_union_left⟩)
    have b : Disjoint R.2 (M p) := by
      by_contra e
      exact bad (hit R a e)
    exact mem_union_right _ (mem_filter.mpr ⟨mem,big _ cr,b.mono_left subset_union_right⟩)
  have le := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add le_rfl (card_union_le ..)))
  change 128*#(remaining N P (fallback N P q)) ≤ #P
  omega

end WA.Exec.Four
