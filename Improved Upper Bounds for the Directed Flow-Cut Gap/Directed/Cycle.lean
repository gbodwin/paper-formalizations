import Directed.Routing
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

namespace Directed.Cycle
open Finset
abbrev V := Fin 5

def succ (a : V) : V := a+1
def arc (a b : V) := b = succ a
instance : DecidableRel arc := fun x y => by unfold arc; infer_instance
def price (i : V) : ℚ := if i = 0 ∨ i = 1 then 3 else 2
def wt (_ : V) : ℚ := 1/2
def mass (i : V) : ℚ := if i = 4 then 2 else 1
def D := farPairs arc wt

theorem positive (x : V) : 0 < price x ∧ 0 < wt x := by
  unfold price wt
  split <;> norm_num

theorem distinct : ∀ x, succ x ≠ x ∧ succ (succ x) ≠ x ∧ succ (succ (succ x)) ≠ x := by
  decide +kernel

theorem required {x b : V} {S : Finset V} (h : Can arc S x b)
    (h0 : b ≠ x) (h1 : b ≠ succ x) (h2 : b ≠ succ (succ x)) :
    succ x ∈ S ∧ succ (succ x) ∈ S := by
  cases h with
  | refl => contradiction
  | edge e => exact (h1 e).elim
  | step e hx tail =>
    unfold arc at e
    subst_vars
    refine ⟨hx,?_⟩
    cases tail with
    | refl => contradiction
    | edge e => exact (h2 e).elim
    | step e hy _ => exact (show _ = succ (succ x) from e) ▸ hy

theorem far_iff (x b : V) : Far arc wt x b ↔ b ≠ x ∧ b ≠ succ x ∧ b ≠ succ (succ x) := by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · rintro rfl
      have := h ∅ (.refl _)
      norm_num at this
    · rintro rfl
      have := h ∅ (.edge rfl)
      norm_num at this
    · rintro rfl
      have := h {succ x} (.step (v := succ x) rfl (by simp) (.edge rfl))
      norm_num [wt] at this
  · rintro ⟨h0,h1,h2⟩ S hs
    obtain ⟨h,h'⟩ := required hs h0 h1 h2
    have he : ({succ (succ x),succ x} : Finset V) ⊆ S := insert_subset h' (singleton_subset_iff.mpr h)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg he (fun y _ _ => (positive y).2.le))
    norm_num [wt,(distinct (succ x)).1]

def routes : Routes arc D V where
  pair i := (i,succ (succ (succ i)))
  path i := [succ i,succ (succ i)]
  valid i := mem_filter.mpr ⟨mem_univ _,(far_iff _ _).mpr
    ⟨(distinct i).2.2,(distinct (succ i)).2.1,(distinct (succ (succ i))).1⟩⟩
  simple i := by
    refine ⟨.step rfl (.step rfl (.edge rfl)),?_⟩
    simp [Ne.symm (distinct i).1,Ne.symm (distinct i).2.1,Ne.symm (distinct i).2.2,
      Ne.symm (distinct (succ i)).1,(distinct (succ i)).2.1,(distinct (succ (succ i))).1]

theorem routed : routes.Routed price mass := by
  constructor
  · intro i
    unfold mass
    split <;> norm_num
  · intro x
    rw [Fin.sum_univ_five]
    fin_cases x <;> norm_num [routes,succ,mass,price]

theorem exact_flow :
    routes.Routed price mass ∧ (∑ i, mass i) = 6 ∧ bill price wt = 6 ∧
    (∀ (I : Type) [Fintype I] (r : Routes arc D I) (f : I → ℚ),
      r.Routed price f → ∑ i, f i ≤ 6) ∧
    (∀ u : V → ℚ, (∀ x, 0 ≤ u x) → (∀ p ∈ D, Far arc u p.1 p.2) → 6 ≤ bill price u) := by
  have hm : ∑ i, mass i = 6 := by norm_num [mass,Fin.sum_univ_five]
  have hb : bill price wt = 6 := by norm_num [bill,price,wt,Fin.sum_univ_five]
  exact ⟨routed,hm,hb, fun _ _ _ _ hr => (routes_weak hr (fun x => (positive x).2.le)
    (covers_iff.mp (far_covers arc wt))).trans_eq hb, fun _ hu hd =>
    hm.symm.trans_le (routes_weak routed hu hd)⟩

theorem cut_iff (X : Finset V) : Cuts arc wt X ↔ ∀ i, i ∈ X ∨ succ i ∈ X := by
  constructor
  · intro h i
    obtain ⟨j,hj⟩ : ∃ j, succ j = i := (show ∀ i, ∃ j, succ j = i by decide) i
    subst i
    obtain ⟨x,hx,he⟩ := (cuts_simple.mp h) _ _
      ((mem_filter.mp (routes.valid j)).2) _ (routes.simple j)
    change x ∈ [succ j,succ (succ j)] at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl
    · exact .inl he
    · exact .inr he
  · intro h a b hf S hs
    obtain ⟨e0,e1,e2⟩ := (far_iff _ _).mp hf
    obtain ⟨hx,hy⟩ := required hs e0 e1 e2
    rcases h (succ a) with e | e
    · exact ⟨_,hx,e⟩
    · exact ⟨_,hy,e⟩

theorem min_cost (X : Finset V) (hx : Cuts arc wt X) : 7 ≤ ∑ x ∈ X, price x := by
  let f (x : V) : ℕ := if x ∈ X then 1 else 0
  have adj (x : V) : 1 ≤ f x + f (succ x) := by
    rcases (cut_iff X).mp hx x with e | e
    · simp [f,e]
    · simp [f,e]
  have h0 : 1 ≤ f 0 + f 1 := adj 0
  have h1 : 1 ≤ f 1 + f 2 := adj 1
  have h2 : 1 ≤ f 2 + f 3 := adj 2
  have h3 : 1 ≤ f 3 + f 4 := adj 3
  have h4 : 1 ≤ f 4 + f 0 := adj 4
  have h : 7 ≤ 3*f 0+3*f 1+2*f 2+2*f 3+2*f 4 := by omega
  have hc : ∑ x ∈ X, price x = ∑ x, price x * (f x : ℚ) := by
    simp only [f, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_ite, mul_one, mul_zero,
      sum_ite_mem, univ_inter]
  rw [hc, Fin.sum_univ_five]
  norm_num only [price]
  norm_num
  exact_mod_cast h

theorem witness : ({0,2,4} : Finset V) ∈ solve arc price wt ∧
    (∑ x ∈ ({0,2,4} : Finset V), price x) = 7 := by
  have h : Cuts arc wt {0,2,4} := (cut_iff _).mpr (by decide +kernel)
  have e : (∑ x ∈ ({0,2,4} : Finset V), price x) = 7 := by norm_num [price]
  exact ⟨solve_spec.mpr ⟨h,fun Y hy => e.trans_le (min_cost Y hy)⟩,e⟩

theorem exact_cut {X : Finset V} (h : X ∈ solve arc price wt) : ∑ x ∈ X, price x = 7 :=
  le_antisymm (((solve_spec.mp h).2 _ (solve_spec.mp witness.1).1).trans_eq witness.2)
    (min_cost X (solve_spec.mp h).1)

end Directed.Cycle
