import VFTEmulators.ThreeMass
namespace VFTEmulators.FilterFan
open Finset
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] {D d : ℕ}
abbrev Tape (I : Type) (D : ℕ) := I → Fin D
abbrev wins (a : I → ℕ) (i : I) (z : Tape I D) := (z i).val < a i
def event (D : ℕ) (a : I → ℕ) (i : I) := univ.filter fun z : Tape I D => wins a i z
def amount (S : Finset I) (a : I → ℕ) (z : Tape I D) := (S.filter fun i => wins a i z).card

theorem sliceCount (p : Tape I D → Prop) [DecidablePred p] (i : I)
    (free : ∀ x y, (∀ j, j ≠ i → x j = y j) → p x = p y)
    (n : ℕ) (le : n ≤ D) :
    D * (univ.filter fun z : Tape I D => p z ∧ (z i).val < n).card =
      n * (univ.filter p).card := by
  let U := univ.filter p
  let T := fun c => U.filter fun z => z i = c
  have same (a b : Fin D) : (T a).card = (T b).card := by
    let f := fun z : Tape I D => Function.update z i (Equiv.swap a b (z i))
    have back (z) : f (f z) = z := by simp [f]
    have ok (z) : p (f z) = p z := free _ _ (by intro j ne;simp [f,ne])
    apply card_bij' (fun z _ => f z) (fun z _ => f z)
    · intro z hz
      obtain ⟨m,r⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(ok _).symm ▸ (mem_filter.mp m).2⟩,by simp [f,r]⟩
    · intro z hz
      obtain ⟨m,r⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(ok _).symm ▸ (mem_filter.mp m).2⟩,by simp [f,r]⟩
    · exact fun z _ => back z
    exact fun z _ => back z
  have full : ∀ a : Fin D, D * (T a).card = U.card := by
    intro a
    have h := sum_card_fiberwise_eq_card_filter (s := U) (t := univ) (fun z => z i)
    change ∑ c, (T c).card = _ at h
    rw [sum_congr rfl (fun c _ => same c a),sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
    simpa using h
  let L := univ.filter fun c : Fin D => c.val < n
  have size : L.card = n := by
    rw [← card_fin n]
    exact card_bij (fun j h => (⟨j.val,(mem_filter.mp h).2⟩ : Fin n)) (fun _ _ => mem_univ _)
      (fun _ _ _ _ e => Fin.ext (congrArg (Fin.val (n := n)) e))
      (fun j _ => ⟨⟨j.val,j.isLt.trans_le le⟩,mem_filter.mpr ⟨mem_univ _,j.isLt⟩,rfl⟩)
  have h := sum_card_fiberwise_eq_card_filter (s := U) (t := L) (fun z => z i)
  have eq : (univ.filter fun z : Tape I D => p z ∧ (z i).val < n) = U.filter fun z => z i ∈ L := by
    ext;simp [U,L]
  rw [eq,← h,Finset.mul_sum]
  change ∑ c ∈ L, D * (T c).card = n * U.card
  simp only [full,sum_const,size,smul_eq_mul]

theorem single (a : I → ℕ) (i : I) (le : a i ≤ D) :
    D * (event D a i).card = a i * Fintype.card (Tape I D) := by
  simpa [event,wins] using sliceCount (D := D) (fun _ => True) i (by intros;rfl) _ le

theorem both (a : I → ℕ) (i j : I) (ne : i ≠ j) (li : a i ≤ D) (lj : a j ≤ D) :
    D^2 * (event D a i ∩ event D a j).card = a i*a j*Fintype.card (Tape I D) := by
  have q := sliceCount (D := D) (wins a i) j (by
    intro x y eq;unfold wins;rw [eq _ ne]) _ lj
  have e : event D a i ∩ event D a j =
      (univ.filter fun z : Tape I D => wins a i z ∧ (z j).val < a j) := by ext;simp [event,wins]
  rw [e,sq,mul_assoc,q]
  change D*(a j*(event D a i).card) = _
  rw [mul_left_comm,single _ _ li];ring
end
end VFTEmulators.FilterFan
