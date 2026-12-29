import Directed.MakeMin
namespace Directed.Maker
open Finset
variable {V : Type} [Fintype V] [LinearOrder V] {G : V → V → Prop} [DecidableRel G]
    {U : Finset V} {B : ℚ} {u : V → ℚ} {a b : V}

def common (G : V → V → Prop) [DecidableRel G] (U : Finset V) (a b : V) :=
  U.filter (fun x => ¬Can G (U.erase x) a b)

def quick (G : V → V → Prop) [DecidableRel G] (U : Finset V) (B : ℚ) (u : V → ℚ)
    (a b : V) : V → ℚ :=
  if Can G U a b then
    let H := common G U a b
    if h : 1 ≤ 4*B ∧ H.Nonempty then
      fun x => if x ∈ U then (if x = H.min' h.2 then 1 else 0) else 1
    else single G U B u a b
  else fun x => if x ∈ U then 0 else 1

theorem quick_spec (hu : ∀ x, 0 ≤ lift u x) (hc : ∀ x ∈ U, lift u x ≤ B)
    (hf : Far G (lift u) a b) (hb : (0:ℝ) ≤ B) :
    let z := lift (quick G U B u a b)
    (∀ x, 0 ≤ z x) ∧ (∀ x ∈ U, z x ≤ 4*(B:ℝ)) ∧ Far G z a b ∧
      (∀ x ∉ U, z x = 1) ∧ ∀ t : V → ℝ, (∀ x, 0 ≤ t x) →
      (∀ x ∈ U, t x ≤ 4*(B:ℝ)) → Far G t a b → ∑ x ∈ U, z x ≤ ∑ x ∈ U, t x := by
  unfold quick
  split
  · rename_i live
    dsimp only
    split
    · rename_i h
      let y := (common G U a b).min' h.2
      obtain ⟨hy,no⟩ := mem_filter.mp (min'_mem _ h.2)
      let z := lift (fun x : V => if x ∈ U then (if x=y then 1 else 0) else 1)
      have e (x) : z x = if x ∈ U then (if x = y then 1 else 0) else 1 := by
        simp [z,lift,y,cond_cast]
      have nn : ∀ x, 0 ≤ z x := by intro x; rw [e]; split_ifs <;> norm_num
      refine ⟨nn,?_,?_,fun x hx => (e x).trans (ite_eq_right hx),?_⟩
      · intro x hx
        change z x ≤ _
        rw [e,ite_eq_left hx]
        split
        · exact_mod_cast h.1
        · positivity
      · intro S path
        by_cases sub : S ⊆ U
        · have ys : y ∈ S := by
            by_contra hn
            exact no (path.mono (fun x hx => mem_erase.mpr ⟨by rintro rfl; contradiction,sub hx⟩))
          exact (show 1 ≤ z y by simp [e,hy,y]).trans (single_le_sum (fun x _ => nn x) ys)
        obtain ⟨x,hx,hn⟩ := not_subset.mp sub
        exact (show 1 ≤ z x by simp [e,hn]).trans (single_le_sum (fun i _ => nn i) hx)
      · intro t _ _ ht
        change (∑ x ∈ U, z x) ≤ _
        rw [sum_congr rfl (show ∀ i ∈ U, z i = (if i=y then (1:ℝ) else 0) from
          fun i hi => (e i).trans (ite_eq_left hi))]
        simpa [show y ∈ U from hy] using ht U live
    · exact single_spec hu hc hf hb
  · rename_i no
    intro z
    have e (x) : z x = if x ∈ U then 0 else 1 := by simp [z,lift,cond_cast]
    have nn : ∀ x, 0 ≤ z x := by intro x; rw [e]; split <;> norm_num
    refine ⟨nn,?_,?_,fun x hx => (e x).trans (ite_eq_right hx),?_⟩
    · intro x hx; rw [e,ite_eq_left hx]; positivity
    · intro S path
      obtain ⟨x,hx,hn⟩ := not_subset.mp (show ¬S ⊆ U from fun sub => no (path.mono sub))
      exact (show 1 ≤ z x by simp [e,hn]).trans (single_le_sum (fun i _ => nn i) hx)
    · intro t ht _ _
      rw [sum_eq_zero (show ∀ i ∈ U, z i = 0 from fun i hi => (e i).trans (ite_eq_left hi))]
      exact sum_nonneg (fun i _ => ht i)
end Directed.Maker
