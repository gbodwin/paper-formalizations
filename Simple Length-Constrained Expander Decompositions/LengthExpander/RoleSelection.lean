import LengthExpander.SupportDispersion

/-! Each unit of node weight keeps one of its two roles in all stages.
Averaging over these choices keeps at least one fourth of all demand units. -/
namespace LengthExpander.Generic
open Finset SimpleGraph
attribute [local instance] Classical.propDecidable
variable {W I : Type*} [Fintype W] [Fintype I]

private theorem quarter (x y : W) (hne : x ≠ y) :
    Fintype.card (W → Bool) ≤
      4 * (univ.filter (fun f : W → Bool => f x = true ∧ f y = false)).card := by
  classical
  let P := fun f : W → Bool => f x = true ∧ f y = false
  let save (f : W → Bool) : {f // P f} × Bool × Bool :=
    (⟨fun z => if z = x then true else if z = y then false else f z,
      by simp [P,hne.symm]⟩, f x, f y)
  have hi : Function.Injective save := by
    intro f g h
    have h1 := congrArg (fun u => u.1.val) h
    have h2 := congrArg (fun u => u.2.1) h
    have h3 := congrArg (fun u => u.2.2) h
    funext z
    by_cases hx : z = x
    · subst z; exact h2
    by_cases hy : z = y
    · subst z; exact h3
    simpa [save,hx,hy] using congrFun h1 z
  have hb := Fintype.card_le_of_injective save hi
  simpa [P,Fintype.card_subtype,mul_comm] using hb

theorem fourth_of_roles (x y : I → W) (hne : ∀ i, x i ≠ y i) (B : ℕ)
    (hb : ∀ f : W → Bool,
      (univ.filter (fun i => f (x i) = true ∧ f (y i) = false)).card ≤ B) :
    Fintype.card I ≤ 4 * B := by
  classical
  let c (i : I) (f : W → Bool) : ℕ := if f (x i) = true ∧ f (y i) = false then 1 else 0
  have hl (i : I) : Fintype.card (W → Bool) ≤ 4 * ∑ f, c i f := by
    simpa [c] using quarter (x i) (y i) (hne i)
  have hu (f : W → Bool) : (∑ i, c i f) ≤ B := by simpa [c] using hb f
  have h := sum_le_sum (s := univ) (fun i _ => hl i)
  rw [← mul_sum,sum_comm (f := c)] at h
  have hm := h.trans (Nat.mul_le_mul_left 4 (sum_le_sum (s := univ) (fun f _ => hu f)))
  simp only [sum_const,card_univ,smul_eq_mul] at hm
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := W → Bool))
  exact hm.trans_eq (by ring)

variable {V : Type*} {A : NodeWeight V} {k : ℕ} {D : Fin k → Demand V}

def role (f : DemandCopies A → Bool) (x : DemandCopies A) : DirectedCopies A :=
  if f x then Sum.inl x else Sum.inr x

theorem role_inj (f : DemandCopies A → Bool) : Function.Injective (role f) := by
  intro x y h
  unfold role at h
  split at h <;> split at h <;> simp_all

@[simp] theorem role_vertex (f : DemandCopies A → Bool) (x : DemandCopies A) :
    copyVertex (role f x) = x.1 := by unfold role; split <;> rfl

variable [Fintype V]

theorem roles_card (a : ∀ i, DemandAllocation (D i) A)
    (hd : SupportDisjoint D) (hne : ∀ i (u : DemandUnits (D i)), (a i).source u ≠ (a i).target u)
    (B : ℕ) (hb : ∀ f : DemandCopies A → Bool,
      ((familyGraph a).comap (role f)).edgeFinset.card ≤ B) :
    (∑ i, demandSize (D i)) ≤ 4 * B := by
  classical
  let X (t : FamilyUnits D) := (a t.1).source t.2
  let Y (t : FamilyUnits D) := (a t.1).target t.2
  have hcard : (∑ i, demandSize (D i)) = Fintype.card (FamilyUnits D) := by
    simp [FamilyUnits,Fintype.card_sigma,demandSize]
  rw [hcard]
  apply fourth_of_roles X Y (fun t => hne t.1 t.2)
  intro f
  let S := univ.filter (fun t => f (X t) = true ∧ f (Y t) = false)
  let e := fun t => s(X t,Y t)
  have he (t : FamilyUnits D) (ht : t ∈ S) :
      (e t).map (role f) = familyEdge a t := by
    obtain ⟨hx,hy⟩ := (mem_filter.mp ht).2
    change s(role f (X t), role f (Y t)) = familyEdge a t
    simp only [role,hx,hy,ite_true,Bool.false_eq_true,ite_false]
    rfl
  refine le_trans (card_le_card_of_injOn e ?_ ?_) (hb f)
  · intro t ht
    apply mem_edgeFinset.mpr
    exact (familyGraph_adj_iff a _ _).mpr ⟨t,he t ht⟩
  · intro t ht u hu h
    apply familyEdge_injective a hd
    rw [← he t ht,← he u hu,h]

end LengthExpander.Generic
