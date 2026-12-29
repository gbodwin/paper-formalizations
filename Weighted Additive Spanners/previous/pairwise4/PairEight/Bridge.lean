import PairEight.Ends
open Finset
namespace WA.Exec.Nine
variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} {F A : Ed V}
  {x y : V} {i j d : ℕ} {Z : Finset V}
local notation "n" => Fintype.card V

def Benefit (G : Graph V) (F : Ed V) (x y : V) (d j : ℕ) (D : Order V) :=
  OK G (F ∪ D.edges) (8*G.W) (x,y) ∨
  ((j+1)*d ≤ 6*#D.lhs ∧ (j+1)*d ≤ 6*#D.rhs ∧
    ∀ R : Finset V, ¬ Disjoint R D.lhs → ¬ Disjoint R D.rhs →
    ∀ C : Ed V, Spans G C (R ×ˢ R) (4*G.W) → OK G (F ∪ D.edges ∪ C) (8*G.W) (x,y))

theorem benefit_ends (light : Light G F d) (p : Path G F x y (dist G x y) i A Z)
    (h : 2*j < i) : Benefit G F x y d j (ends F x y A j) := by
  let l := front F n x A j
  let r := front F n y l.rest j
  let D := ends F x y A j
  have t := tight_dist G x y
  obtain ⟨⟨b,c,m,U,left,q,eq,ei,_,next⟩,_⟩ := two_cuts p t h
  rw [eq] at t
  have rev : Tight G y l.tip c := fun _ w => (t.parts left q).2 _ w.rev
  obtain ⟨f,g,o,T,right,mid,ec,_,_,last⟩ :=
    front_spec q.rev rev (show j < m by omega) (card_le_univ _)
  rw [ec] at rev
  obtain ⟨ln,lh⟩ := side_spec light left (t.parts left q).1 next
  obtain ⟨rn,rh⟩ := side_spec light right (rev.parts right mid).1 last
  refine .inr ⟨ln,rn,?_⟩
  intro R hl hr C sp _
  obtain ⟨u,hu,hU⟩ := not_disjoint_iff.mp hl
  obtain ⟨v,hv,hV⟩ := not_disjoint_iff.mp hr
  obtain ⟨a₁,b₁,h₁,⟨_,_,_,_,p₁⟩,le₁⟩ := lh u hU
  obtain ⟨a₂,b₂,h₂,⟨_,_,_,_,p₂⟩,le₂⟩ := rh v hV
  have w := (p₁.append mid.rev).append p₂.rev
  have core := sp.2 (u,v) (mem_product.mpr ⟨hu,hv⟩) ⟨_,w.use w.sub⟩
  have incl : l.paid ∪ r.paid ⊆ F ∪ D.edges := by
    intro e he
    by_cases hf : e ∈ F
    · exact mem_union_left _ hf
    exact mem_union_right _ (mem_sdiff.mpr ⟨he,hf⟩)
  have path := ((h₁.mono ((union_subset subset_union_left (subset_union_left.trans incl)).trans
    subset_union_left)).add (core.mono subset_union_right)).add
    (h₂.mono ((union_subset subset_union_left (subset_union_right.trans incl)).trans subset_union_left)).rev
  exact path.weaken (by dsimp; linarith [w.lower])

def prepare (N : Network V) (F : Ed V) (j : ℕ) (p : V × V) : Order V :=
  match Pair.route N F p.1 p.2 with
  | none => ⟨∅,∅,∅⟩
  | some r => if r.count ≤ 2*j then ⟨r.edges \ F,∅,∅⟩ else ends F p.1 p.2 r.edges j

theorem prepare_spec (N : Network V) (light : Light N.real F d) (j : ℕ) (p : V × V) :
    let D := prepare N F j p
    D.edges ⊆ N.E ∧ #D.edges ≤ 2*j ∧ Benefit N.real F p.1 p.2 d j D := by
  unfold prepare
  cases e : Pair.route N F p.1 p.2 with
  | none =>
    exact ⟨empty_subset _,by simp,.inl (fun reach => (Pair.absent e reach).elim)⟩
  | some r =>
    obtain ⟨_,path,cost,_⟩ := Pair.route_spec e
    by_cases small : r.count ≤ 2*j
    · simp only [small,↓reduceIte]
      refine ⟨sdiff_subset.trans path.sub,cost.le.trans small,.inl (fun _ => (path.use ?_).weaken
        (by dsimp; linarith [N.real.nonneg]))⟩
      intro a ha
      by_cases hf : a ∈ F
      · exact mem_union_left _ hf
      exact mem_union_right _ (mem_sdiff.mpr ⟨ha,hf⟩)
    simp only [small,↓reduceIte]
    have big := Nat.lt_of_not_ge small
    obtain ⟨_,_,_,_,_,sz,sub⟩ := two_cuts path (tight_dist _ _ _) big
    exact ⟨sub.trans (sdiff_subset.trans path.sub),sz.le,benefit_ends light path big⟩

end WA.Exec.Nine
