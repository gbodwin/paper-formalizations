import Hierarchy.Margin
set_option autoImplicit false
namespace Hierarchy.Upper.Boundary
open scoped Classical
open Finset
noncomputable section

def line2 : Graph Bool :=
  ⟨fun x y => x ≠ y,fun h => Ne.symm h,fun _ h => h rfl⟩

def targets : Finset (Sym2 Bool) :=
  ((pairs line2 Set.univ ∅).filter (fun t => t.1 ≠ t.2)).image (fun t => s(t.1,t.2))

/-- Both vertices are centers and there is no promotion. In the literal
strict rule the value is at most one, irrespective of how improvements
are evaluated. Cost is the one missing edge. -/
theorem strict_value :
    Local line2 (subgraph line2 ∅) Set.univ 1 0 1 ∧
    targets = {s(false,true)} ∧ Shortest line2 false true 1 ∧
    ¬Near (subgraph line2 ∅) false true 3 ∧
    (∀ W ⊆ targets, ¬({(false,true)} : Edges Bool).card < W.card) := by
  have t : targets = {s(false,true)} := by
    apply Subset.antisymm
    · intro p hp
      obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp hp
      have d : x ≠ y := (mem_filter.mp h).2
      cases x <;> cases y <;> first | exact (d rfl).elim | exact mem_singleton.mpr rfl |
        exact mem_singleton.mpr Sym2.eq_swap
    apply singleton_subset_iff.mpr
    refine mem_image.mpr ⟨(false,true),mem_filter.mpr ⟨?_,by decide⟩,rfl⟩
    have m (A B : Set Bool) (h : false ∈ A) (k : true ∈ A) (e : ¬Access line2 B 1 false) :
        (false,true) ∈ pairs line2 A B :=
      mem_filter.mpr ⟨mem_univ _,h,k,1,AdjNear (by exact Bool.false_ne_true),e⟩
    exact m _ _ trivial trivial (by rintro ⟨_,h,_⟩; contradiction)
  have low (H : Graph Bool) (f : Bool → ℕ)
      (g : ∀ a b, H.adj a b → f b ≤ f a + 1) (n : ℕ) (w : Walk H.adj false true n) :
      f true ≤ f false + n := w.lower f g
  refine ⟨fun x y _ _ _ => Or.inr ⟨⟨x,trivial,(Near.refl _ _).weaken (by decide)⟩,
    ⟨y,trivial,(Near.refl _ _).weaken (by decide)⟩⟩,t,
    ⟨Walk.step Bool.false_ne_true,?_⟩,?_,?_⟩
  · intro n w
    simpa using low line2 (fun a => if a then 1 else 0) (by intro a b _; split <;> omega) n w
  · rintro ⟨n,w,h⟩
    have e := low _ (fun a => if a then 4 else 0) (by
      intro a b g
      have : arc (∅ : Edges Bool) a b := g.2
      simp [arc] at this) _ w
    simp at e
    omega
  · intro W h
    rw [t] at h
    simpa using card_le_card h

/-- Lower bound on the number produced by the recurrence. It is not
a lower bound on actual spanner error. Even κ=0 has this obstruction. -/
theorem recurrence_floor (ℓ κ k : ℕ) :
    (4*(k+1)+2)*(ℓ-1)^k ≤ complete ℓ 1 κ (k+1) := by
  induction k with
  | zero => simp [complete,incomplete,extra]
  | succ k ih =>
    have h : (ℓ-1)^(k+1) ≤ incomplete ℓ 1 κ (k+1) := by
      rw [incomplete]
      exact (Nat.pow_le_pow_left (Nat.sub_le ℓ 1) _).trans (by omega)
    rw [complete]
    apply le_trans _ (le_max_right _ _)
    have e := Nat.mul_le_mul_left (ℓ-1) ih
    rw [pow_succ] at h ⊢
    linarith only [e,h,Nat.zero_le (extra 1 (k+1+1))]

open Filter Topology

theorem eventual_floor (κ k : ℕ) {c : ℝ} (hc : c < 4*((k:ℝ)+1)+2) :
    ∀ᶠ ℓ : ℕ in atTop, c * (ℓ:ℝ)^k < (complete ℓ 1 κ (k+1) : ℝ) := by
  let a : ℝ := 4*((k:ℝ)+1)+2
  have t : Tendsto (fun ℓ : ℕ => (1:ℝ)-1/(ℓ:ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_natCast_atTop_atTop.const_div_atTop (1:ℝ))
  have l : Tendsto (fun ℓ : ℕ => a*(1-1/(ℓ:ℝ))^k) atTop (𝓝 a) := by
    simpa using (t.pow k).const_mul a
  filter_upwards [l.eventually_const_lt hc,eventually_ge_atTop (1:ℕ)] with ℓ h hl
  have hp : (0:ℝ) < ℓ := by exact_mod_cast hl
  have b := mul_lt_mul_of_pos_right h (pow_pos hp k)
  rw [mul_assoc,← mul_pow,sub_mul,one_mul,one_div,inv_mul_cancel₀ hp.ne'] at b
  apply b.trans_le
  have r := Nat.cast_le (α := ℝ) |>.mpr (recurrence_floor ℓ κ k)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hl] at r
  push_cast at r
  exact r
end
end Hierarchy.Upper.Boundary
