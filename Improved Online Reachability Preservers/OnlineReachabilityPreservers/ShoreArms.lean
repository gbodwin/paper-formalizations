import OnlineReachabilityPreservers.ShoreGuards

/-! A position may name arbitrary forbidden paths. Should one arm
exist despite these exclusions, reserve all of its auxiliary paths
as well before seeking an arm in the other direction. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Shore
open Finset Comparison Detour
variable {n p W g q h : ℕ} {src rows : Family n p} {i : Fin p} {x : Fin n}

def Arms (src rows : Family n p) (W g q : ℕ) (i : Fin p) (x : Fin n) (F : Finset (Fin p)) :=
  ∃ A B, Fresh (Using src rows W g i) q x A ∧
    Fresh (flip (Using src rows W g i)) q x B ∧
    Disjoint A B ∧ Disjoint (A ∪ B) F

def Robust (src rows : Family n p) (W g q h : ℕ) (i : Fin p) (x : Fin n) :=
  ∀ F : Finset (Fin p), i ∉ F → F.card ≤ h → Arms src rows W g q i x F

theorem forbid (no : ¬ Robust src rows W g q h i x) :
    ∃ G : Finset (Fin p), i ∉ G ∧ G.card ≤ h+4*q ∧ ¬ Both src rows W g q i x G := by
  unfold Robust at no
  push Not at no
  obtain ⟨F,off,small,fail⟩ := no
  by_cases first : ∃ A, Fresh (Using src rows W g i) q x A ∧ Disjoint A F
  · obtain ⟨A,chain,apart⟩ := first
    obtain ⟨out,bound⟩ := chain.bounds (i:=i) (fun _ _ _ e => ⟨e.1,e.2.1⟩)
    refine ⟨F ∪ A,fun m => (mem_union.mp m).elim off out,
      (card_union_le ..).trans (Nat.add_le_add small bound),?_⟩
    rintro ⟨_,B,other,clean⟩
    obtain ⟨left,right⟩ := disjoint_union_right.mp clean
    exact fail ⟨A,B,chain,other,right.symm,disjoint_union_left.mpr ⟨apart,left⟩⟩
  exact ⟨F,off,by omega,fun pair => first pair.1⟩

open scoped Classical in
noncomputable def weakMass (src rows : Family n p) (W g q h : ℕ) :=
  ∑ i, ((rows i).toFinset.filter fun x => ¬ Robust src rows W g q h i x).card

def armLoss (h q : ℕ) := 4*(h+4*q)*(4*(8*q))

theorem weak_cut (ss : ∀ i, (rows i).Nodup) (src : Family n p) (W g h : ℕ) (pq : 0 < q) :
    ∃ out : Family n p, (∀ i, (out i).Sublist (rows i)) ∧
      weakMass src rows W g q h ≤ armLoss h q * mass out ∧
      ∀ i, ∀ x ∈ out i, ¬ Hub src out W g q i x := by
  classical
  let weak (i) := (rows i).filter fun x => decide (¬ Robust src rows W g q h i x)
  have sub i : (weak i).Sublist (rows i) := List.filter_sublist
  have nd i := (sub i).nodup (ss i)
  have massEq : weakMass src rows W g q h = mass weak := by
    refine sum_congr rfl fun i _ => ?_
    rw [← List.toFinset_card_of_nodup (nd i)]
    congr 1
    ext
    simp [weak]
  have chooseG (i : Fin p) (x : Fin n) :
      ∃ G : Finset (Fin p), i ∉ G ∧ G.card ≤ h+4*q ∧
        (x ∈ weak i → ¬ Both src rows W g q i x G) := by
    by_cases hx : x ∈ weak i
    · obtain ⟨G,off,sz,fail⟩ := forbid
        (show ¬ Robust src rows W g q h i x from of_decide_eq_true (List.mem_filter.mp hx).2)
      exact ⟨G,off,sz,fun _ => fail⟩
    exact ⟨∅,by simp,by simp,fun a => (hx a).elim⟩
  choose G off sz fail using chooseG
  obtain ⟨mid,part,big,avoid⟩ := cut_incidence Prod.fst nd
    (by positivity : 0 < h+4*q) (fun a => G a.1 a.2) (fun _ => off _ _) (fun _ => sz _ _)
  have incl i := (part i).trans (sub i)
  obtain ⟨out,cut,keep,ok⟩ := guard_cut ss incl src W g pq
  refine ⟨out,fun i => (cut i).trans (incl i),?_,?_⟩
  · rw [massEq,armLoss,mul_assoc]
    exact big.trans (Nat.mul_le_mul_left _ keep)
  intro i x hx hub
  have on := (cut i).subset hx
  apply fail i x ((part i).subset on)
  apply ok i x hub
  exact fun j mem => List.eq_nil_iff_forall_not_mem.mpr fun z hz => avoid i x on j z hz mem

end OnlineReachabilityPreservers.Shore
