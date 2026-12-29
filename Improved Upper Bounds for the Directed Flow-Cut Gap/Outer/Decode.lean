import Outer.Interior
namespace Directed.Outer
open Ram Weighted Finset
variable {V : Type} [LinearOrder V] {m : V → ℕ}

def tally (x : V) : List (Copies m) → Paid ℕ
  | [] => (0,1)
  | y::t =>
    let a := tally x t
    (if y.1 = x then a.1+1 else a.1,a.2+10)

theorem tally_spec (x : V) (t : List (Copies m)) :
    (tally x t).1 = (t.filter (fun y => decide (y.1=x))).length ∧
    (tally x t).2 ≤ sweep t.length 10 := by
  induction t with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons y t ih =>
    constructor
    · by_cases e : y.1=x <;> simp [tally,e,ih.1]
    · simp only [tally,sweep,List.length_cons] at *
      omega

theorem tally_iff (x : V) {t : List (Copies m)} (nd : t.Nodup) :
    (tally x t).1 = m x ↔ ∀ i : Fin (m x), (⟨x,i⟩ : Copies m) ∈ t.toFinset := by
  let p := fun y : Copies m => decide (y.1=x)
  let f : Fin (m x) → Copies m := fun i => ⟨x,i⟩
  let F := univ.image f
  have sz : F.card = m x := by
    rw [show F = univ.image f from rfl,card_image_of_injective _ (by
      intro i j h; exact eq_of_heq (Sigma.mk.inj h).2),card_univ,Fintype.card_fin]
  have sub : (t.filter p).toFinset ⊆ F := by
    rintro ⟨z,i⟩ hi
    have a := (List.mem_filter.mp (List.mem_toFinset.mp hi)).2
    have e : z=x := of_decide_eq_true a
    subst z
    exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
  rw [(tally_spec x t).1,←List.toFinset_card_of_nodup (nd.filter p)]
  constructor
  · intro c i
    have e := eq_of_subset_of_card_le sub (le_of_eq (sz.trans c.symm))
    have u : f i ∈ (t.filter p).toFinset := e.symm ▸ (show f i ∈ F from mem_image_of_mem f (mem_univ i))
    exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp u)).1
  intro a
  have u : F ⊆ (t.filter p).toFinset := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_toFinset.mp (a i),by simp [p,f]⟩)
  exact (congrArg Finset.card (Subset.antisymm sub u)).trans sz

variable [Fintype V]
def flags (m : V → ℕ) (L : Finset V) (t : List (Copies m)) :=
  write (ids V) fun x =>
    let a := tally x t
    (decide (a.1 = m x ∧ x ∉ L),a.2+8)

theorem flags_spec (L : Finset V) (t : List (Copies m)) (nd : t.Nodup) :
    (flags m L t).2 ≤ selectFee (Fintype.card V) (Fintype.card (Copies m)) ∧
    ∀ x, (get false x (flags m L t).1).1 = true ↔ x ∈ decode m t.toFinset \ L := by
  have l : t.length ≤ Fintype.card (Copies m) := by
    rw [←List.toFinset_card_of_nodup nd]; exact card_le_univ _
  unfold flags
  constructor
  · apply le_trans (write_fee (p:=8+sweep (Fintype.card (Copies m)) 10) ?_)
    · rw [ids_size]; exact le_rfl
    intro i _
    have a := (tally_spec i t).2.trans (show sweep t.length 10 ≤ sweep (Fintype.card (Copies m)) 10 by
      unfold sweep; gcongr)
    dsimp only
    omega
  intro x
  rw [write_eq,get_eq _ _ (ids_all x)]
  simp [decode,tally_iff x nd]
end Directed.Outer
