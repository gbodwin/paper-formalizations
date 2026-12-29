import VFTEmulators.ScanProduct
namespace VFTEmulators.Gadget
open Finset N FilterFan
open scoped Classical ENNReal
noncomputable section
variable {m p d b : ℕ} (J : Net m) (R : Finset (Coin (N m p)))

section
variable {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]
def select (S : Finset I) (H : X → I → Prop) (x : X) := S.filter (H x)
theorem selectLaw {D : ℕ} {a : I → ℕ} {H : X → I → Prop} {K : Y → I → Prop}
    (pos : 0 < D) (l : trialLaw D a H) (r1 : trialLaw D a K)
    (S : Finset I) (P : Finset I → Prop) :
    cutCount (fun x => P (select S H x)) * Fintype.card Y =
      cutCount (fun x => P (select S K x)) * Fintype.card X := by
  have eq {A : Type} (L : A → I → Prop) : (fun x => P (select S L x)) =
      fun x => P (S ∩ flags L x) := by
    funext x
    apply congrArg P;ext;simp [select,flags]
  rw [eq H,eq K]
  exact sameLaw pos l r1 (fun B => P (S ∩ B))

theorem countSubset (P : X → Prop) {S : Finset X} (h : ∀ x, P x → x ∈ S) : cutCount P ≤ S.card :=
  card_le_card fun _ a => h _ (mem_filter.mp a).2
theorem inheritRisk {D : ℕ} {a : I → ℕ} {H : X → I → Prop}
    (pos : 0 < D) (le : ∀ i, a i ≤ D) (l : trialLaw D a H)
    (S : Finset I) (P : Finset I → Prop)
    {u v : ℕ} (bad : Finset (FilterFan.Tape I D))
    (rare : u * bad.card ≤ v * total I D)
    (safe : ∀ z ∉ bad, P (S.filter fun i => FilterFan.wins a i z)) :
    ∃ E : Finset X, u * E.card ≤ v * Fintype.card X ∧ ∀ t ∉ E, P (select S H t) := by
  let ok := fun z : FilterFan.Tape I D => fun i => FilterFan.wins a i z
  let C := fun B => ¬ P B
  have e := selectLaw pos l (slotLaw a le) S C
  have sz : cutCount (fun z => C (select S ok z)) ≤ bad.card := by
    apply countSubset
    intro z h
    by_contra missing
    have eq : select S ok z = S.filter (fun i => FilterFan.wins a i z) := by ext;simp [select,ok]
    exact h (by rw [eq];exact safe z missing)
  refine ⟨univ.filter (fun t => C (select S H t)),?_,?_⟩
  · have nonempty : 0 < total I D := Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0,pos⟩⟩
    apply le_of_mul_le_mul_right _ nonempty
    have aux : (univ.filter (fun t => C (select S H t))).card = cutCount (fun t => C (select S H t)) := by
      unfold cutCount;apply congrArg Finset.card;ext;simp
    rw [aux]
    change u * cutCount (fun t => C (select S H t)) * Fintype.card (FilterFan.Tape I D) ≤ _
    rw [mul_assoc,e,← mul_assoc]
    exact (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ sz).trans rare)).trans_eq (by
      rw [mul_assoc,mul_comm (total I D),mul_assoc])
  intro t h
  by_contra failed
  exact h (mem_filter.mpr ⟨mem_univ _,failed⟩)
end

end
end VFTEmulators.Gadget
