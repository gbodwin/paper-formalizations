import Mathlib.Combinatorics.Hall.Finite
import OnlineReachabilityPreservers.StraitComparison

/-! An integer potential for a finite assignment with optional edges.
A Hall deficit on tight edges would strictly lower its total cost. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Separator.Ferry
open Finset
variable {α : Type*} [Fintype α] {w : α → α → ℤ → Prop} {a b : α → ℤ}

def Feasible (w : α → α → ℤ → Prop) (a b : α → ℤ) :=
  ∀ x y t, w x y t → a y + t ≤ b x

def value (a b : α → ℤ) := ∑ x, (b x - a x)

def Optimal (w : α → α → ℤ → Prop) (a b : α → ℤ) :=
  Feasible w a b ∧ ∀ u v, Feasible w u v → value a b ≤ value u v

theorem minimum (diag : ∀ x, w x x 0) (H : ℤ) (hi : ∀ x y t, w x y t → t ≤ H) :
    ∃ a b, Optimal w a b := by
  classical
  let P (n : ℕ) := ∃ u v, Feasible w u v ∧ (value u v).toNat = n
  have ex : ∃ n, P n :=
    ⟨_,fun _ => 0,fun _ => H,fun x y t e => by simpa using hi x y t e,rfl⟩
  obtain ⟨a,b,h,c⟩ := Nat.find_spec ex
  refine ⟨a,b,h,fun u v q => ?_⟩
  have top : Nat.find ex ≤ (value u v).toNat := Nat.find_min' ex ⟨u,v,q,rfl⟩
  have z : 0 ≤ value u v :=
    sum_nonneg fun x _ => sub_nonneg.mpr (by simpa using q x x 0 (diag x))
  omega

def Tight (w : α → α → ℤ → Prop) (a b : α → ℤ) (x y : α) :=
  ∃ t, w x y t ∧ a y + t = b x

theorem Optimal.matching (o : Optimal w a b) :
    ∃ f : Equiv.Perm α, ∀ x, Tight w a b x (f x) := by
  classical
  let N (x) := univ.filter (Tight w a b x)
  have hall (S : Finset α) : S.card ≤ (S.biUnion N).card := by
    let T := S.biUnion N
    let tag (S : Finset α) (x : α) : ℤ := if x ∈ S then 1 else 0
    have ok : Feasible w (fun x => a x - tag T x) (fun x => b x - tag S x) := by
      intro x y t edge
      have bound := o.1 x y t edge
      by_cases h : x ∈ S
      · by_cases k : y ∈ T
        · simp [tag,h,k];omega
        have ne : a y + t ≠ b x := fun e => k (mem_biUnion.mpr
          ⟨x,h,mem_filter.mpr ⟨mem_univ _,t,edge,e⟩⟩)
        simp [tag,h,k];omega
      simp only [tag,ite_eq_right h]
      split <;> omega
    have le := o.2 _ _ ok
    have count (R : Finset α) : ∑ x, tag R x = (R.card : ℤ) := by
      simp [tag]
    unfold value at le
    simp only [sum_sub_distrib,count] at le
    change S.card ≤ T.card
    omega
  obtain ⟨f,inj,hit⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),
    fun x => (mem_filter.mp (hit x)).2⟩

end OnlineReachabilityPreservers.Comparison.Separator.Ferry
