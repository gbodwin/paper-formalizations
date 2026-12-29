import PairFour.Scale
open Finset
namespace WA.Exec.Demand
open Nine (ends front two_cuts side_spec front_spec)
variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} {F A : Ed V}
  {x y : V} {i j d : ℕ} {Z : Finset V}
local notation "n" => Fintype.card V

theorem middle {N : Network V} {L : ℕ}
    (light : Light N.real F d) (p : Path N.real F x y (dist N.real x y) i A Z)
    (h : 2*j < i) (le : i ≤ L) :
    let D := ends F x y A j
    (j+1)*d ≤ 6*#D.lhs ∧ (j+1)*d ≤ 6*#D.rhs ∧
    ∀ R : Finset V, ¬ Disjoint R D.lhs → ¬ Disjoint R D.rhs →
    Can N.real (F ∪ D.edges ∪ Four.links N F L R) x y (dist N.real x y + 4*N.real.W) := by
  let G := N.real
  let l := front F n x A j
  let r := front F n y l.rest j
  let D := ends F x y A j
  have t := tight_dist G x y
  obtain ⟨⟨b,c,m,U,left,q,eq,ei,_,next⟩,_⟩ := two_cuts p t h
  rw [eq] at t
  have rev : Tight G y l.tip c := fun _ w => (t.parts left q).2 _ w.rev
  obtain ⟨f,g,o,T,right,mid,ec,em,_,last⟩ :=
    front_spec q.rev rev (show j < m by omega) (card_le_univ _)
  rw [ec] at rev
  obtain ⟨ln,lh⟩ := side_spec light left (t.parts left q).1 next
  obtain ⟨rn,rh⟩ := side_spec light right (rev.parts right mid).1 last
  refine ⟨ln,rn,?_⟩
  intro R hl hr
  obtain ⟨u,hu,hU⟩ := not_disjoint_iff.mp hl
  obtain ⟨v,hv,hV⟩ := not_disjoint_iff.mp hr
  obtain ⟨a₁,b₁,h₁,p₁,le₁⟩ := lh u hU
  obtain ⟨a₂,b₂,h₂,p₂,le₂⟩ := rh v hV
  have central : Feasible N.real F _ _ o g := ⟨_,le_rfl,_,_,mid.rev⟩
  have link := Four.bought hu hv (((p₁.add central).add p₂.rev).relax (show j+o+j ≤ L by omega))
  have incl : l.paid ∪ r.paid ⊆ F ∪ D.edges := by
    intro e he
    by_cases hf : e ∈ F
    · exact mem_union_left _ hf
    exact mem_union_right _ (mem_sdiff.mpr ⟨he,hf⟩)
  have path := ((h₁.mono ((union_subset subset_union_left (subset_union_left.trans incl)).trans
    subset_union_left)).add (link.mono (union_subset_union subset_union_left Subset.rfl))).add
    (h₂.mono ((union_subset subset_union_left (subset_union_right.trans incl)).trans subset_union_left)).rev
  change a₁+b₁ ≤ b+2*N.real.W at le₁
  change a₂+b₂ ≤ f+2*N.real.W at le₂
  exact path.weaken (by linarith)

end WA.Exec.Demand
