import Grid22
noncomputable section
open scoped Classical
open Finset Real
namespace Wrap
variable {I U V : Type} [Fintype I]

structure Box (U V : Type) where
  row : U → Prop
  col : V → Prop
  c : ℝ

def Box.hit (b : Box U V) (p : U × V) := b.row p.1 ∧ b.col p.2
def Box.atP (b : Box U V) (p : U × V) := if b.hit p then b.c else 0
def value (A : I → Box U V) (p : U × V) := ∑ i, (A i).atP p
def active (A : I → Box U V) (p : U × V) := univ.filter fun i => (A i).hit p
def depthTwo (A : I → Box U V) := ∀ p, (active A p).card ≤ 2
def join (b e : Box U V) (z : ℝ) : Box U V :=
  ⟨fun x => b.row x ∧ e.row x,fun y => b.col y ∧ e.col y,z⟩
theorem join_hit (b e : Box U V) (z : ℝ) (p : U × V) :
    (join b e z).hit p ↔ b.hit p ∧ e.hit p := by
  simp only [join,Box.hit]
  tauto

def fixPair (d : I → ℝ) (i k : I) := if i = k then (0:ℝ) else (d i+d k)/2

def replace (A : I → Box U V) (d : I → ℝ) (s : Finset I) :
    I ⊕ (↥s × ↥s) → Box U V
  | .inl i => {A i with c := (A i).c - d i}
  | .inr (i,k) => join (A i.val) (A k.val) (fixPair d i.val k.val)

theorem readout (A : I → Box U V) (d : I → ℝ) (s : Finset I)
    (p : U × V) (f : ℝ → ℝ) (hf : f 0 = 0) :
    (∑ j, f ((replace A d s j).atP p)) =
      (∑ i ∈ active A p, f ((A i).c-d i)) +
      ∑ i ∈ active A p, ∑ k ∈ active A p,
        if i ∈ s ∧ k ∈ s then f (fixPair d i k) else 0 := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  congr 1
  · rw [active,sum_filter]
    apply sum_congr rfl
    intro i _
    have e : (replace A d s (.inl i)).hit p ↔ (A i).hit p := Iff.rfl
    simp only [Box.atP,e]
    split <;> simp [replace,hf]
  · simp only [replace,Box.atP,join_hit]
    have aux (g : I → I → ℝ) : (∑ i : ↥s, ∑ k : ↥s, g i k) = ∑ i ∈ s, ∑ k ∈ s, g i k := by
      simp_rw [Finset.sum_coe_sort s (g _)]
      exact Finset.sum_coe_sort s (fun i => ∑ k ∈ s, g i k)
    rw [aux (fun i k => f (if (A i).hit p ∧ (A k).hit p then (join (A i) (A k) (fixPair d i k)).c else 0))]
    have lift (g : I → ℝ) : ∑ i ∈ s, g i = ∑ i, if i ∈ s then g i else 0 := by
      rw [← sum_filter]
      simp
    simp_rw [lift,active,sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases h : (A i).hit p <;> by_cases hi : i ∈ s <;> simp [h,hi,hf]
    rw [lift]
    apply sum_congr rfl
    intro k _
    by_cases hk : k ∈ s <;> by_cases h' : (A k).hit p <;> simp [hk,h',hf,join]

theorem raw (A : I → Box U V) {r : ℕ} (hr : 0 < r) (hi : Fintype.card I ≤ r)
    {t : ℝ} (ht : 0 < t) :
    ∃ (d : I → ℝ) (s : Finset I), s.card*s.card ≤ r ∧
      ∀ p, (active A p).card ≤ 2 → |value A p| < t →
        value (replace A d s) p = value A p ∧
        (∑ j, |(replace A d s j).atP p|) ≤ 18*√r*t := by
  obtain ⟨d,s,hs,hb,h0,hp⟩ := grid hr hi (fun i => (A i).c) ht
  refine ⟨d,s,hs,?_⟩
  intro p ha
  have hv : value A p = ∑ i ∈ active A p, (A i).c := by
    simp only [value,active,sum_filter,Box.atP]
  have hv' := readout A d s p id rfl
  simp only [id_eq] at hv'
  intro h
  unfold value at hv
  unfold value
  rw [hv',readout A d s p (fun z => |z|) abs_zero,hv]
  unfold value at h
  rw [hv] at h
  have nn : 0 ≤ 6*√r*t := by positivity
  rcases show (active A p).card = 0 ∨ (active A p).card = 1 ∨ (active A p).card = 2 by omega with h'|h'|h'
  · rw [card_eq_zero.mp h']
    simp only [sum_empty,zero_add,true_and]
    positivity
  · obtain ⟨i,he⟩ := card_eq_one.mp h'
    rw [he,sum_singleton] at h
    have he' := h0 i h
    have hi' := hb i
    rw [he'] at hi'
    simp [he,fixPair,he']
    simp only [sub_zero] at hi'
    linarith
  · obtain ⟨i,k,hik,he⟩ := card_eq_two.mp h'
    have hki := Ne.symm hik
    rw [he,sum_pair hik] at h
    have hh : (if i ∈ s ∧ k ∈ s then (d i+d k)/2 else 0) = (d i+d k)/2 ∧
        |d i+d k| ≤ 6*√r*t := by
      by_cases hz : d i+d k = 0
      · simp [hz,nn]
      obtain ⟨hh1,hh2,hh3⟩ := hp i k h hz
      exact ⟨ite_eq_left ⟨hh1,hh2⟩,hh3⟩
    have hvk : (if k ∈ s ∧ i ∈ s then (d k+d i)/2 else 0) = (d i+d k)/2 := by
      simp only [add_comm (d k),and_comm (a := k ∈ s) (b := i ∈ s)]
      exact hh.1
    have absif (P : Prop) [Decidable P] (z : ℝ) :
        (if P then |z| else 0) = |if P then z else 0| := by split <;> simp
    simp only [he,sum_pair hik,fixPair,ite_true,ite_self,hik,hki,ite_false,abs_zero,absif,
      hh.1,hvk,zero_add,add_zero]
    constructor
    · ring
    · rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith [hh.2,hb i,hb k]

theorem local_sum (A : I → Box U V) {r : ℕ} (hr : 0 < r) (hi : Fintype.card I ≤ r)
    (hd : depthTwo A) {t : ℝ} (ht : 0 < t) :
    ∃ (J : Type) (_ : Fintype J) (B : J → Box U V),
      Fintype.card J ≤ 2*r ∧ ∀ p, |value A p| < t →
        value B p = value A p ∧ (∑ j, |(B j).atP p|) ≤ 18*√r*t := by
  obtain ⟨d,s,hs,h⟩ := raw A hr hi ht
  refine ⟨I ⊕ (↥s × ↥s),inferInstance,replace A d s,?_,fun p => h p (hd p)⟩
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_coe]
  omega
end Wrap
