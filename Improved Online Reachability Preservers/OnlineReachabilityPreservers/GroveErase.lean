import OnlineReachabilityPreservers.GroveStep

/-! A row of length m loses at most 5m/12 incidences in expectation. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Grove
open Finset Equiv
variable {V : Type*} [Fintype V] [LinearOrder V] {E : V → V → Prop}

theorem erase (s : V → V → Bool) (rank : V → ℕ) (inc : ∀ x y, E x y → rank x < rank y)
    (single : ∀ x y z, E x z → E y z → x = y) (A : Finset V) :
    ∃ D : Perm V → Finset V, 12*(∑ f, (D f).card) ≤ 5*Fintype.card (Perm V)*A.card ∧
      ∀ f, ∀ x ∈ A, ∀ y ∈ A, E x y → x ∉ D f → y ∉ D f → Rise s f x y := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hit : ∃ x ∈ A, ∃ y ∈ A, E x y
    · obtain ⟨u,mu,v,mv,ne,c,P,cheap,cut⟩ := step s A rank inc single hit
      let B := (A.erase u).erase v
      have small : B ⊂ A := (erase_subset _ _).trans_ssubset (erase_ssubset mu)
      obtain ⟨D,bound,ok⟩ := ih B small
      obtain ⟨F,lose,cost⟩ := price cheap c
      refine ⟨fun f => D f ∪ F f,?_,?_⟩
      · have eq : A.card = B.card + 2 := by
          have one := card_erase_add_one mu
          have two := card_erase_add_one (mem_erase.mpr ⟨ne.symm,mv⟩ : v ∈ A.erase u)
          unfold B
          omega
        have l := sum_le_sum (s := univ) fun f _ => card_union_le (D f) (F f)
        rw [sum_add_distrib] at l
        rw [eq,mul_add]
        apply (Nat.mul_le_mul_left 12 l).trans
        omega
      intro f x mx y my xy ox oy
      simp only [mem_union,not_or] at ox oy
      by_cases t : x = u ∨ x = v ∨ y = u ∨ y = v
      · obtain ⟨center,valid⟩ := cut x mx y my xy t
        refine valid f (lose f ?_)
        rcases center with rfl|rfl
        · exact ox.2
        exact oy.2
      simp only [not_or] at t
      exact ok f x (mem_erase.mpr ⟨t.2.1,mem_erase.mpr ⟨t.1,mx⟩⟩)
        y (mem_erase.mpr ⟨t.2.2.2,mem_erase.mpr ⟨t.2.2.1,my⟩⟩) xy ox.1 oy.1
    exact ⟨fun _ => ∅,by simp,fun _ x mx y my xy => (hit ⟨x,mx,y,my,xy⟩).elim⟩

end OnlineReachabilityPreservers.Detour.Grove
