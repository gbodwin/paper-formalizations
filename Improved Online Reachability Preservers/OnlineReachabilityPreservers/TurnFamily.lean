import OnlineReachabilityPreservers.TurnBridge

/-! Choose the bridges with separate auxiliary vertices as well as rows. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [DecidableEq I] [DecidableEq V] {rows : I → List V}
  {i j k : I} {x y z : V} {r : ℕ}

private theorem four {A : Type*} [DecidableEq A] (a b c d : A) :
    ({a,b,c,d} : Finset A).card ≤ 4 := by
  iterate 3 refine (card_insert_le ..).trans (Nat.succ_le_succ ?_)
  simp

private theorem union_four {A : Type*} [DecidableEq A] {n : ℕ} (S : Fin n → Finset A)
    (small : ∀ l, (S l).card ≤ 4) : (univ.biUnion S).card ≤ 4*n := by
  refine card_biUnion_le.trans ?_
  have lim := sum_le_sum (s := univ) (fun l _ => small l)
  rwa [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm] at lim

theorem through_family (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (xy : Before rows i x y) (yz : Before rows j y z) (zx : Before rows k z x)
    (left : ExtendTurn rows (4*r+5) false k x z) (right : ExtendTurn rows (4*r+5) false j z y)
    (n : ℕ) (le : n ≤ r+1) :
    ∃ g : Fin n → Bridge (Before rows) 5, (∀ l, Through i j k x y z (g l)) ∧
      ∀ l m, l ≠ m → Disjoint (outerRows (g l)) (outerRows (g m)) ∧
        Disjoint (outerVertices (g l)) (outerVertices (g m)) := by
  induction n with
  | zero => exact ⟨Fin.elim0,fun l => Fin.elim0 l,fun l => Fin.elim0 l⟩
  | succ n ih =>
    obtain ⟨g,valid,pair⟩ := ih (by omega)
    let R := fun l => outerRows (g l)
    let S := fun l => outerVertices (g l)
    have sm := union_four R (fun _ => four ..)
    have low := union_four S (fun _ => four ..)
    obtain ⟨b,hb,dr,ds⟩ := through_avoiding ij ik jk xy yz zx left right
      (univ.biUnion R) (univ.biUnion S) (by omega) (by omega)
    have one (l) : Disjoint (outerRows b) (R l) :=
      dr.mono_right (fun _ h => mem_biUnion.mpr ⟨l,mem_univ _,h⟩)
    have two (l) : Disjoint (outerVertices b) (S l) :=
      ds.mono_right (fun _ h => mem_biUnion.mpr ⟨l,mem_univ _,h⟩)
    refine ⟨Fin.cons b g,?_,?_⟩
    · intro l
      cases l using Fin.cases with
      | zero => exact hb
      | succ l => simpa using valid l
    intro l m diff
    cases l using Fin.cases <;> cases m using Fin.cases
    · exact (diff rfl).elim
    · simp only [Fin.cons_zero,Fin.cons_succ]
      exact ⟨one _,two _⟩
    · simp only [Fin.cons_zero,Fin.cons_succ]
      exact ⟨(one _).symm,(two _).symm⟩
    · simp only [Fin.cons_succ]
      exact pair _ _ (fun eq => diff (congrArg Fin.succ eq))

theorem Through.row {b : Bridge (Before rows) 5} (h : Through i j k x y z b) (q : Fin 6) :
    b.arc q ∈ [j,k] ∨ b.arc q ∈ outerRows b := by
  have hk := h.2.2.2.2.1
  have hj : b.arc 5 = j := h.2.2.2.2.2
  fin_cases q <;> simp [outerRows,hk,hj]

end OnlineReachabilityPreservers.Detour
