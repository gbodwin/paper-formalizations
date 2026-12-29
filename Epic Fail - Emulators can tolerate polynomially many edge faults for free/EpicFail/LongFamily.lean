import EpicFail.PackGirth
import EpicFail.LegRatio
noncomputable section
namespace EpicFail.Pack
open EpicFail.Odd EpicFail.LongLegs

variable {K : Type} [Fintype K] [Field K] [DecidableEq K] {S : Finset K} {q : ℕ}

theorem exact_mean (S : Finset K) (card : Fintype.card K = q) (hq : 0 < q) :
    mean (graph S) = ((q:ℝ)^2+128*(S.card:ℝ)^2)/(q+128*(S.card:ℝ)) := by
  rw [mean,size,order,card]
  push_cast
  field_simp

theorem regular (card : Fintype.card K = q) (hq : 16 ≤ q) (hs : S.card = q/8) :
    (q:ℝ)/16 ≤ mean (graph S) ∧ mean (graph S) ≤ (q:ℝ)/4 ∧
    ∀ x, mean (graph S)/4 ≤ (incident (graph S) x).card ∧
      ((incident (graph S) x).card : ℝ) ≤ 16*mean (graph S) := by
  have lo : (q:ℝ) ≤ 16*S.card := by exact_mod_cast (show q ≤ 16*S.card by omega)
  have hi : 8*(S.card:ℝ) ≤ q := by exact_mod_cast (show 8*S.card ≤ q by omega)
  have pos : 0 < q := by omega
  obtain ⟨a,b⟩ := mean_bounds (by positivity) lo hi
  rw [← exact_mean S card pos] at a b
  refine ⟨a,b,fun x => ?_⟩
  rw [incident_degree]
  cases x.1 <;> simp only [allowed,Finset.card_univ,card] <;> constructor <;> linarith

/-- The pigeonhole factor uses only the 2q³ vertices in the full copy. -/
theorem full_count (card : Fintype.card K = q) (hq : 16 ≤ q) (S : Finset K) :
    ∃ s t : V S, ∃ P : Finset (List (V S) × List (V S)),
      (∀ p ∈ P, Pair (graph S) s t (q/2) p) ∧
      ((q:ℝ)/2)^(q/2) ≤ 2*(q:ℝ)^3*P.card := by
  let _ : DecidableEq (V S) := inferInstance
  let inc := fun x : Cell S none => (⟨none,x⟩ : V S)
  let D := Finset.univ.image inc
  have mem (x : V S) : x ∈ D ↔ x.1 = none := by
    rcases x with ⟨i,y⟩
    constructor
    · intro h
      obtain ⟨z,_,eq⟩ := Finset.mem_image.mp h
      exact congrArg Sigma.fst eq.symm
    · intro h
      change i = none at h
      subst i
      exact Finset.mem_image.mpr ⟨y,Finset.mem_univ _,rfl⟩
  have sz : D.card = 2*q^3 := by
    have inj : Function.Injective inc := by intro a b eq; simpa [inc] using eq
    unfold D
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,cells]
    simp [allowed,card]; ring
  have reg : ∀ x ∈ D, (nbr (graph S) x).card = q := by
    intro x hx
    rw [degree,(mem x).mp hx,allowed,Finset.card_univ,card]
  have closed : ∀ x ∈ D, ∀ y ∈ nbr (graph S) x, y ∈ D := by
    intro x hx y hy
    exact (mem y).mpr ((induced.mp (Finset.mem_filter.mp hy).2).1.symm.trans ((mem x).mp hx))
  obtain ⟨t,ht⟩ := Finset.card_pos.mp (show 0 < D.card by rw [sz]; have : 0 < q := (by omega); positivity)
  obtain ⟨s,_,P,good,num⟩ := packed reg closed t ht
    (show q/2+(q-q/2) ≤ q by omega) (by omega)
  refine ⟨s,t,P,good,?_⟩
  rw [sz] at num
  have h : (q:ℝ)/2 ≤ ↑(q-q/2 : ℕ) := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    exact_mod_cast (show q ≤ (q-q/2)*2 by omega)
  exact (pow_le_pow_left₀ (by positivity) h _).trans (by exact_mod_cast num)

/-- Fixed k = 3, f = 1 and empty block set. The path lists omit the start.
The degree comparison constants are independent of q. -/
structure Family {U : Type} [DecidableEq U] [Fintype U] (H : Edges U) (q : ℕ) : Prop where
  order : Fintype.card U = 2*q^2*(q+128*(q/8))
  size : H.card = q^2*(q^2+128*(q/8)^2)
  simple : ∀ u, s(u,u) ∉ H
  girth : Baseline.HighGirth H 3
  ranked : ∃ ρ : Sym2 U → ℕ, Set.InjOn ρ (H : Set _) ∧ Double H ρ 3 ∅
  budgets : (∅ : Blocks U).card ≤ 1*H.card ∧ ∀ e ∈ H, (partners ∅ e).card ≤ 1
  avg : (q:ℝ)/16 ≤ mean H ∧ mean H ≤ (q:ℝ)/4
  degrees : ∀ u, mean H/4 ≤ (incident H u).card ∧ ((incident H u).card : ℝ) ≤ 16*mean H
  pairs : ∃ s t : U, ∃ P : Finset (List U × List U),
    (∀ p ∈ P, Pair H s t (q/2) p) ∧
    ((q:ℝ)/2)^(q/2) ≤ 2*(q:ℝ)^3*P.card ∧
    (2:ℝ)^(q/2)/(8*(q:ℝ)^2) ≤ (P.card:ℝ)/mean H ^ (q/2-1)

theorem family (card : Fintype.card K = q) (hq : 16 ≤ q) (hs : S.card = q/8) :
    Family (graph S) q := by
  let _ : DecidableEq (V S) := inferInstance
  obtain ⟨a,b,c⟩ := regular card hq hs
  obtain ⟨s,t,P,valid,count⟩ := full_count card hq S
  have pos : 0 < q := by omega
  refine ⟨by rw [order,card,hs],by rw [size,card,hs],simple,girth _,?_,?_,⟨a,b⟩,c,
    s,t,P,valid,count,ratio (by positivity) (lt_of_lt_of_le (by positivity) a) b (by omega) count⟩
  · let e := Fintype.equivFin (Sym2 (V S))
    exact ⟨fun x => (e x).val,fun _ _ _ _ h => e.injective (Fin.ext h),no_blocks _ _⟩
  · simp [partners,Three.row]

end EpicFail.Pack
