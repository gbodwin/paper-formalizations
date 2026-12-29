import FixedStretch.Shares
namespace FixedStretch.Transfer
open Finset
attribute [local instance] Classical.propDecidable
variable {X : Type} [DecidableEq X] [Fintype X]
def PatchIn (P : Finset (Point X)) (T t : ℕ) : Prop :=
  ∃ (b : Bool) (A W : Finset X), A.card = T ∧ W.card = t ∧
      ∀ x ∈ A, ∀ y ∈ W, entry b x y ∈ P

theorem no_cover {P : Finset (Point X)} {T t : ℕ} (h : ¬ PatchIn P T t)
    (b : Bool) (U N : Finset X) : NoPatch U N (slice P b) T t := by
  intro A _ ha
  by_contra! he
  obtain ⟨A',hs,he'⟩ := exists_subset_card_eq ha
  obtain ⟨W,hw,hw'⟩ := exists_subset_card_eq he.le
  refine h ⟨b,A',W,he',hw',?_⟩
  intro x hx y hy
  have hh := hw hy
  simp only [mem_filter] at hh
  exact (mem_filter.mp (hh.2 x (hs hx))).2

def fibre (P : Finset (Point X)) (b : Bool) (x : X) :=
  P.filter fun e => axis b e = x

theorem slice_card (P : Finset (Point X)) (b : Bool) (x : X) :
    (slice P b x).card ≤ (fibre P b x).card := by
  apply card_le_card_of_injOn (entry b x)
  · exact fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).2,by cases b <;> rfl⟩
  intro u _ v _ e
  cases b <;> simpa [entry] using e

noncomputable def hub (P : Finset (Point X)) (b : Bool) (d : ℕ) :=
  univ.filter fun x => d ≤ (fibre P b x).card

noncomputable def overload (P : Finset (Point X)) (b : Bool) (S : Finset (Panel X))
    (B T d : ℕ) (x : X) :=
  (fibre P b x).filter fun e => x ∉ hub P b d ∧
    T < (P.filter fun z => axis (!b) z = axis (!b) e ∧ clash S B b e z).card

theorem over_bound {S : Finset (Panel X)} {P : Finset (Point X)} {B T d J t : ℕ}
    (hs : S ⊆ full P) (h : ¬ PatchIn P T t)
    (hj : d*T + 2^J*t*J < J*B) (b : Bool) (x : X) :
    (overload P b S B T d x).card ≤ 2^J*t := by
  by_cases hx : x ∈ hub P b d
  · simp [overload,hx]
  have hd : (fibre P b x).card ≤ d :=
    (lt_of_not_ge fun h' => hx (mem_filter.mpr ⟨mem_univ _,h'⟩)).le
  let N := univ.filter fun z => B ≤ (slice P b x ∩ slice P b z).card
  have hm := few_saturated (slice P b x) N (slice P b) T t J B (no_cover h b _ _)
    (fun _ hz => (mem_filter.mp hz).2)
    (lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right T
      ((slice_card _ _ _).trans hd)) _) hj)
  apply le_trans _ hm
  apply card_le_card_of_injOn (axis (!b))
  · intro e he
    obtain ⟨hf,_,ht⟩ := mem_filter.mp he
    obtain ⟨hp,heq⟩ := mem_filter.mp hf
    have hr : entry b x (axis (!b) e) = e := by rw [← heq,restore]
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by rw [hr];exact hp⟩,?_⟩
    let V := P.filter fun z => axis (!b) z = axis (!b) e ∧ clash S B b e z
    have hv : T ≤ (V.erase e).card := by
      rw [card_erase_eq_ite]
      change T < V.card at ht
      split <;> omega
    apply hv.trans
    apply card_le_card_of_injOn (axis b)
    · intro z hz
      obtain ⟨hne,hz'⟩ := mem_erase.mp hz
      obtain ⟨hp',hc,hcl⟩ := mem_filter.mp hz'
      have hz'' : entry b (axis b z) (axis (!b) e) = z := by rw [← hc,restore]
      have hn : x ≠ axis b z := fun eq => hne (by rw [← eq,hr] at hz'';exact hz''.symm)
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,shared hs b x _ (axis (!b) e) hn
        (by rw [hr,hz''];exact hcl)⟩,mem_filter.mpr ⟨mem_univ _,by rw [hz''];exact hp'⟩⟩
    intro u hu v hv' ee
    have h₁ := (mem_filter.mp (mem_erase.mp hu).2).2.1
    have h₂ := (mem_filter.mp (mem_erase.mp hv').2).2.1
    exact (restore b u).symm.trans ((congrArg₂ (entry b) ee (h₁.trans h₂.symm)).trans (restore b v))
  intro u hu v hv ee
  have h₁ := (mem_filter.mp (mem_filter.mp hu).1).2
  have h₂ := (mem_filter.mp (mem_filter.mp hv).1).2
  exact (restore b u).symm.trans ((congrArg₂ (entry b) (h₁.trans h₂.symm) ee).trans (restore b v))

noncomputable def waste (P Q : Finset (Point X)) (b : Bool) (S : Finset (Panel X))
    (B T d : ℕ) := (Q.filter fun e => axis b e ∈ hub P b d) ∪
      univ.biUnion (overload P b S B T d)

theorem light {P Q : Finset (Point X)} {b : Bool} {S : Finset (Panel X)} {B T d : ℕ}
    (hp : Q ⊆ P) (e : Point X) (he : e ∈ P) (hw : e ∉ waste P Q b S B T d)
    (hq : e ∈ Q) :
    (Q.filter fun z => axis (!b) z = axis (!b) e ∧ clash S B b e z).card ≤ T := by
  apply le_trans (card_le_card (filter_subset_filter _ hp))
  by_contra! h
  have hn : axis b e ∉ hub P b d := fun hm => hw (mem_union_left _ (mem_filter.mpr ⟨hq,hm⟩))
  exact hw (mem_union_right _ (mem_biUnion.mpr ⟨_,mem_univ _,mem_filter.mpr
    ⟨mem_filter.mpr ⟨he,rfl⟩,hn,h⟩⟩))
end FixedStretch.Transfer
