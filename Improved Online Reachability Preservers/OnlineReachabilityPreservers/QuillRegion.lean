import OnlineReachabilityPreservers.QuillBill

/-! One pair of colorings and one rectangle for all four roles. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Quill
open Finset Corner
local notation "Before" => SourceAudit.BeforeIn
variable {n p k q B i j t C M : ℕ} {rows : Family n p} {S : Finset (Point n p)}
variable {e : Point n p} {f : Palette n p q}

def Can (rows : Family n p) (k : ℕ) (S : Finset (Point n p))
    (e : Point n p) (R : Mask n p) (a : Role) : Prop :=
  ∃ d, d+2 ≤ k ∧ ∃ b : Bridge (Before rows) d, InSet S b ∧ root a b = e ∧
    labels b ⊆ R.1 ∧ vertices b ⊆ R.2

def Joint (rows : Family n p) (k : ℕ) (S : Finset (Point n p))
    (e : Point n p) (R : Mask n p) : Prop := ∀ a, Can rows k S e R a

open Classical in
noncomputable def wins (rows : Family n p) (k q : ℕ) (S : Finset (Point n p))
    (e : Point n p) : Finset (Palette n p q) :=
  univ.filter fun f => Joint rows k S e (boxOf e f)

theorem aligned [NeZero q] {T : Finset (Point n p)} {c : Fin q} {d : ℕ}
    (sub : T ⊆ S) (same : ∀ x ∈ T, f.1 x.1 - f.2 x.2 = c)
    {b : Bridge (Before rows) d} (lim : d+2 ≤ k) (on : InSet T b) (a : Role) :
    Can rows k S (root a b) (boxOf (root a b) f) a := by
  obtain ⟨left,right⟩ := constant (f := f.1) (g := f.2) same on
  refine ⟨d,lim,b,on.mono sub,rfl,?_,?_⟩
  · exact fun x m => mem_filter.mpr ⟨mem_univ _,(left x m).trans (left _ (corners a).1).symm⟩
  · exact fun y m => mem_filter.mpr ⟨mem_univ _,(right y m).trans (right _ (corners a).2).symm⟩

theorem missing [NeZero q] (ss : ∀ i, (rows i).Nodup) (full : FullMaximum n p k B)
    (sub : S ⊆ pieceIncidences rows univ) (f : Palette n p q) (a : Role)
    {T : Finset (Point n p)} (on : T ⊆ S)
    (bad : ∀ e ∈ T, ¬ Can rows k S e (boxOf e f) a) : T.card ≤ q*B := by
  classical
  let h (x : Point n p) := f.1 x.1 - f.2 x.2
  let part (c) := T.filter fun x => h x = c
  have small (c : Fin q) (_ : c ∈ univ) : (part c).card ≤ B := by
    by_contra! many
    have st : part c ⊆ T := filter_subset _ _
    obtain ⟨d,lim,b,ok⟩ := Corner.find ss full ((st.trans on).trans sub) many
    exact bad _ (st (ok.has a)) (aligned (c := c) (st.trans on)
      (fun _ m => (mem_filter.mp m).2) lim ok a)
  rw [card_eq_sum_card_fiberwise (f := h) (t := univ) (fun _ _ => mem_univ _)]
  exact (sum_le_sum small).trans_eq (by simp)

end OnlineReachabilityPreservers.Comparison.Quill
