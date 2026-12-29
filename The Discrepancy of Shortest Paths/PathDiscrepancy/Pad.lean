import PathDiscrepancy.Post

/-! Convert a hard column restriction into a binary input type. -/
namespace PathDiscrepancy.Reconstruction
open Finset
variable {V I : Type*} [DecidableEq V]

def pad (Y : Finset V) (x : Word Y) : Word V :=
  fun v => if h : v ∈ Y then x ⟨v,h⟩ else false

@[simp] theorem pad_val {Y : Finset V} (x : Word Y) (v : Y) : pad Y x v = x v := by
  simp [pad,v.property]

theorem pad_flip (Y : Finset V) (x : Word Y) (i : Y) :
    pad Y (flip i x) = flip i.val (pad Y x) := by
  funext v
  by_cases h : v ∈ Y
  · have he : (⟨v,h⟩ : Y) = i ↔ v = i.val := Subtype.ext_iff
    simp [pad,flip,h,he]
  · have ne : v ≠ i.val := fun e => h (e.symm ▸ i.property)
    simp [pad,flip,h,ne]

theorem wrong_card (Y : Finset V) (x y : Word Y) :
    (wrong x y).card = (deltaSet Y (pad Y x) (pad Y y)).card := by
  have eq : (wrong x y).image Subtype.val = deltaSet Y (pad Y x) (pad Y y) := by
    ext v
    constructor
    · intro h
      obtain ⟨u,hu,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨u.property,by simpa using (mem_filter.mp hu).2⟩
    · intro h
      obtain ⟨hv,diff⟩ := mem_filter.mp h
      refine mem_image.mpr ⟨⟨v,hv⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
      simpa [pad,hv] using diff
  rw [← eq,card_image_of_injective _ Subtype.val_injective]

def Separated (P : Finset I) (row : I → Finset V) (Y : Finset V) (k d : ℕ) : Prop :=
  ∀ x y : V → Bool, Y.card ≤ k * (deltaSet Y x y).card →
    ∃ i ∈ P, d < (query Y (row i) x - query Y (row i) y).natAbs

theorem many_bits {P : Finset I} {row : I → Finset V} {Y : Finset V} {k d : ℕ}
    (sep : Separated P row Y k d) (hk : 0 < k) : d < Y.card := by
  have eq : deltaSet Y (fun _ => true) (fun _ => false) = Y := by simp [deltaSet]
  obtain ⟨i,_,h⟩ := sep (fun _ => true) (fun _ => false) (by
    rw [eq]
    exact Nat.le_mul_of_pos_left _ hk)
  rw [← show linearAnswer Y (row i) (fun _ => true) =
      query Y (row i) (fun _ => true) - query Y (row i) (fun _ => false) by
        rw [query_difference,eq],linearAnswer_eq] at h
  have h' : d < (Y ∩ row i).card := by simpa [sign] using h
  exact h'.trans_le (card_le_card inter_subset_left)

variable {Ω R : Type*} {E : Events Ω}
variable [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Arbitrary output laws. The good event may guarantee accuracy on many
more rows than are needed here. The estimator cannot depend on the input. -/
theorem no_linear {P : Finset I} {row : I → Finset V} {Y : Finset V} {k d : ℕ}
    (sep : Separated P row Y k d) (hk : 0 < k) (large : k ≤ d)
    (μ : Word V → Prob E R) (A : Word V → Set Ω) (out : Ω → I → R)
    (a δ s : R) (ha : 0 ≤ a) (eps : a ≤ 2) (prob : s ≤ 1)
    (scale : 6 ≤ (k:R)*s) (privacy : (k:R)*δ ≤ 1)
    (dp : ∀ x i B, E.ok B → (μ x).val B ≤ a * (μ (flip i x)).val B + δ)
    (meas : ∀ x, E.ok (A x)) (success : ∀ x, s ≤ (μ x).val (A x))
    (accurate : ∀ x o, o ∈ A x → ∀ i ∈ P, 2 * |(query Y (row i) x : R) - out o i| ≤ (d : R)) :
    False := by
  have bits : k ≤ Fintype.card Y := by
    rw [Fintype.card_coe]
    exact large.trans (many_bits sep hk).le
  refine reconstruction (fun x => μ (pad Y x)) (fun x => A (pad Y x)) k a δ s
    (fun x => meas _) (fun x => success _) ?_ ?_ hk bits ha eps prob scale privacy
  · intro x i B h
    rw [pad_flip]
    exact dp _ _ _ h
  · intro x y o hx hy
    rw [Fintype.card_coe,wrong_card]
    exact decode_close sep _ _ (out o) (accurate _ _ hx) (accurate _ _ hy)

end PathDiscrepancy.Reconstruction
