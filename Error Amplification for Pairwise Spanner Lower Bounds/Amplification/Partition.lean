import Amplification.Counting
import Mathlib.Algebra.BigOperators.Ring.Finset
open Finset Fintype
namespace Amplification.Partition
open scoped Classical
noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y) (b : ℕ)

abbrev Fiber (y : Y) := {x // f x = y}
abbrev m (y : Y) := Fintype.card (Fiber f y)
abbrev Bin := Σ y : Y, Fin (m f y / b)
abbrev Slot := Σ y : Y, Fin (m f y / b + 1)

lemma total : ∑ y, m f y = Fintype.card X := by
  simpa only [Fintype.card_sigma] using Fintype.card_congr (Equiv.sigmaFiberEquiv f)

lemma bin_card : Fintype.card (Bin f b) = ∑ y, m f y / b := by
  simp only [Bin,Fintype.card_sigma,Fintype.card_fin]

lemma slot_card : Fintype.card (Slot f b) = Fintype.card (Bin f b) + Fintype.card Y := by
  simp only [Slot,Fintype.card_sigma,Fintype.card_fin,sum_add_distrib,
    sum_const,card_univ,smul_eq_mul,mul_one]

lemma bin_le : Fintype.card (Bin f b) * b ≤ Fintype.card X := by
  rw [bin_card,← total f]
  simpa only [sum_mul] using sum_le_sum (s := univ) (fun y _ => Nat.div_mul_le_self (m f y) b)

lemma bin_loss (hb : 0 < b) :
    Fintype.card X ≤ Fintype.card (Bin f b) * b + Fintype.card Y * (b-1) := by
  have h (y : Y) : m f y ≤ m f y / b * b + (b-1) := by
    have := Nat.lt_div_mul_add (a := m f y) hb
    omega
  simpa only [sum_add_distrib,← sum_mul,← bin_card,total,sum_const,card_univ,smul_eq_mul]
    using sum_le_sum (s := univ) (fun y _ => h y)

def index {n : ℕ} (i : Fin (n / b)) (j : Fin b) : Fin n :=
  ⟨i.val*b+j.val,lt_of_lt_of_le
    (by rw [Nat.succ_mul]; omega : i.val*b+j.val < (i.val+1)*b)
    ((Nat.mul_le_mul_right b i.isLt).trans (Nat.div_mul_le_self n b))⟩

def take (i : Bin f b) (j : Fin b) : Fiber f i.1 :=
  (Fintype.equivFin _).symm (index b i.2 j)

def unpack (p : Bin f b × Fin b) : X := (take f b p.1 p.2).val

omit [Fintype Y] in
lemma owns (i : Bin f b) (j : Fin b) : f (unpack f b (i,j)) = i.1 :=
  (take f b i j).property

omit [Fintype Y] in
lemma unpack_inj : Function.Injective (unpack f b) := by
  rintro ⟨⟨y,i⟩,j⟩ ⟨⟨z,i'⟩,j'⟩ he
  have hy : y = z := (owns f b ⟨y,i⟩ j).symm.trans ((congrArg f he).trans (owns f b ⟨z,i'⟩ j'))
  subst z
  have h : take f b ⟨y,i⟩ j = take f b ⟨y,i'⟩ j' := Subtype.ext he
  have hi : i.val * b + j.val = i'.val * b + j'.val :=
    congrArg Fin.val ((Fintype.equivFin _).symm.injective h)
  rcases lt_trichotomy i.val i'.val with hl|hl|hl
  · have := Nat.mul_le_mul_right b hl
    rw [Nat.succ_mul] at this
    omega
  · have h₁ := Fin.ext hl
    subst i'
    have h₂ : j = j' := Fin.ext (by omega)
    subst j'
    rfl
  · have := Nat.mul_le_mul_right b hl
    rw [Nat.succ_mul] at this
    omega

def serial (x : X) : Fin (m f (f x)) := Fintype.equivFin _ ⟨x,rfl⟩
def slot (x : X) : Slot f b :=
  ⟨f x,⟨(serial f x).val / b, Nat.lt_succ_of_le (Nat.div_le_div_right (serial f x).isLt.le)⟩⟩

omit [Fintype Y] in
lemma slot_bounded (hb : 0 < b) (s : Slot f b) :
    (univ.filter fun x => slot f b x = s).card ≤ b := by
  rcases s with ⟨y,i⟩
  let A := univ.filter fun x => slot f b x = ⟨y,i⟩
  have cover (x : X) (h : x ∈ A) :
      ∃ z : Fin (m f y), ((Fintype.equivFin (Fiber f y)).symm z).val = x ∧ z.val / b = i.val := by
    have he := (mem_filter.mp h).2
    have hf : f x = y := congrArg Sigma.fst he
    subst y
    refine ⟨serial f x,by simp [serial],?_⟩
    exact congrArg (fun s : Slot f b => s.2.val) he
  have sub : A ⊆ (univ.filter (fun z : Fin (m f y) => z.val / b = i.val)).image
      (fun z => ((Fintype.equivFin (Fiber f y)).symm z).val) := by
    intro x hx
    obtain ⟨z,hz,hq⟩ := cover x hx
    exact mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,hq⟩,hz⟩
  refine ((card_le_card sub).trans card_image_le).trans ?_
  apply le_trans _ (card_range b).le
  apply card_le_card_of_injOn (fun z => z.val % b)
  · exact fun z _ => mem_range.mpr (Nat.mod_lt _ hb)
  intro u hu v hv he
  have h₁ := Nat.mod_add_div u.val b
  have h₂ := Nat.mod_add_div v.val b
  rw [(mem_filter.mp hu).2] at h₁
  rw [(mem_filter.mp hv).2] at h₂
  change u.val % b = v.val % b at he
  exact Fin.ext (by omega)

end
end Amplification.Partition
