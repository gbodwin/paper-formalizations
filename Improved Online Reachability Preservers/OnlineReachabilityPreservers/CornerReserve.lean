import OnlineReachabilityPreservers.CornerColors

/-! Most incidences in a large set can still anchor a bridge after
arbitrary small sets of other paths and vertices are forbidden. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Corner
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p k B r : ℕ} {rows : Family n p}
variable {S T : Finset (Point n p)}

def Ready (rows : Family n p) (k r : ℕ) (S : Finset (Point n p)) (j : Role)
    (e : Point n p) : Prop :=
  ∀ D : Finset (Fin p), ∀ E : Finset (Fin n), e.1 ∉ D → e.2 ∉ E →
    D.card ≤ r → E.card ≤ r →
    ∃ d, d+2 ≤ k ∧ ∃ b : Bridge (Before rows) d, InSet S b ∧ root j b = e ∧
      Disjoint (labels b) D ∧ Disjoint (vertices b) E

theorem scarce (ss : ∀ i, (rows i).Nodup) (full : FullMaximum n p k B)
    (sub : S ⊆ pieceIncidences rows univ) (inside : T ⊆ S) (j : Role)
    (blocked : ∀ e ∈ T, ¬ Ready rows k r S j e) :
    T.card ≤ cost r * B := by
  classical
  unfold Ready at blocked
  push Not at blocked
  choose! D E hd he sd se hit using blocked
  obtain ⟨f,U,ut,ku,paths⟩ := separate T Prod.fst D hd sd
  obtain ⟨g,V,vu,kv,nodes⟩ := separate U Prod.snd E (fun e h => he e (ut h)) (fun e h => se e (ut h))
  obtain ⟨c,W,wv,kw,same⟩ := align V (fun e => f e.1) (fun e => g e.2)
  have le : W.card ≤ B := by
    by_contra! many
    have ws := wv.trans (vu.trans (ut.trans inside))
    obtain ⟨d,lim,b,on⟩ := find ss full (ws.trans sub) many
    have ha := wv (on.has j)
    obtain ⟨left,right⟩ := constant (f:=f) (g:=g) (c:=c) same on
    have hp : Disjoint (labels b) (D (root j b)) := by
      refine disjoint_left.mpr fun x hx h => ?_
      exact paths _ (vu ha) (mem_image.mpr ⟨x,h,(left x hx).trans
        (left _ (corners j).1).symm⟩)
    have hv : Disjoint (vertices b) (E (root j b)) := by
      refine disjoint_left.mpr fun x hx h => ?_
      exact nodes _ ha (mem_image.mpr ⟨x,h,(right x hx).trans
        (right _ (corners j).2).symm⟩)
    exact hit _ (ut (vu ha)) d lim b (on.mono ws) rfl hp hv
  have other := kw.trans (Nat.mul_le_mul_left _ le)
  exact (ku.trans (Nat.mul_le_mul_left _ (kv.trans (Nat.mul_le_mul_left _ other)))).trans_eq
    (by unfold cost; ring)

def price (r : ℕ) := 4*cost r

open Classical in
noncomputable def core (rows : Family n p) (k r : ℕ) (S : Finset (Point n p)) :=
  S.filter fun e => ∀ j, Ready rows k r S j e

theorem core_mem {e : Point n p} :
    e ∈ core rows k r S ↔ e ∈ S ∧ ∀ j, Ready rows k r S j e := by
  classical
  exact mem_filter

theorem prune (ss : ∀ i, (rows i).Nodup) (full : FullMaximum n p k B)
    (sub : S ⊆ pieceIncidences rows univ) (r : ℕ) :
    S.card ≤ (core rows k r S).card + price r * B := by
  classical
  let low (j : Role) := S.filter fun e => ¬ Ready rows k r S j e
  have size (j : Role) : (low j).card ≤ cost r * B :=
    scarce ss full sub (filter_subset _ _) j fun _ he => (mem_filter.mp he).2
  let a := low .sourceRiver
  let b := low .targetRiver
  let c := low .firstArc
  let d := low .lastArc
  have split : S ⊆ core rows k r S ∪ ((a ∪ b) ∪ (c ∪ d)) := by
    intro e he
    simp only [mem_union,core_mem,a,b,c,d,low,mem_filter,he,true_and]
    by_cases all : ∀ j, Ready rows k r S j e
    · exact .inl all
    push Not at all
    obtain ⟨j,h⟩ := all
    right
    cases j <;> tauto
  have bound := (card_le_card split).trans (card_union_le ..)
  refine bound.trans (Nat.add_le_add_left ?_ _)
  have sizes := (card_union_le (a ∪ b) (c ∪ d)).trans
    (Nat.add_le_add (card_union_le a b) (card_union_le c d))
  exact sizes.trans ((Nat.add_le_add
    (Nat.add_le_add (size .sourceRiver) (size .targetRiver))
    (Nat.add_le_add (size .firstArc) (size .lastArc))).trans_eq (by unfold price;ring))

end OnlineReachabilityPreservers.Comparison.Corner
