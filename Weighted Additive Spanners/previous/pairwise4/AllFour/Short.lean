import AllFour.Purchases
open Finset
namespace WA.Exec.Four
open Nine (front front_spec)
variable {V : Type} [LinearOrder V] [Fintype V] {N : Network V} {F A : Ed V}
  {x y : V} {i d L : ℕ} {Z : Finset V} {G : Graph V} {a : ℝ}
local notation "n" => Fintype.card V

theorem degree (light : Light G F d) (p : Path G F x y a 0 A Z)
    (next : ∃ v, s(y,v) ∈ G.E ∧ s(y,v) ∉ F) : d ≤ #(Pair.around F Z) := by
  obtain ⟨v,e,miss⟩ := next
  obtain ⟨R,sz,adj⟩ := light.2 y v e miss
  have sub : R ⊆ Pair.around F Z :=
    fun _ hr => Nine.near_iff.mpr ⟨y,p.ends.2,(adj _ hr).1⟩
  exact sz.ge.trans (card_le_card sub)

/-- No paid ends. The free prefix and suffix still expose both endpoints of
the first and last omitted edges, even for a single omission. -/
theorem short (light : Light N.real F d) (p : Path N.real F x y (dist N.real x y) i A Z)
    (hi : 0 < i) (cap : i ≤ L) :
    let D := Nine.ends F x y A 0
    d ≤ #D.lhs ∧ d ≤ #D.rhs ∧
    ∀ R : Finset V, ¬ Disjoint R D.lhs → ¬ Disjoint R D.rhs →
    Can N.real (F ∪ links N F L R) x y (dist N.real x y + 4*N.real.W) := by
  let l := front F n x A 0
  have t := tight_dist N.real x y
  obtain ⟨b,c,m,U,left,q,eq,ei,_,next⟩ := front_spec p t hi (card_le_univ _)
  rw [eq] at t
  have rev : Tight N.real y l.tip c := fun _ w => (t.parts left q).2 _ w.rev
  obtain ⟨f,g,o,T,right,mid,ec,em,_,last⟩ :=
    front_spec q.rev rev (show 0 < m by omega) (card_le_univ _)
  rw [ec] at rev
  have lh := (Nine.side_spec light left (t.parts left q).1 next).2
  have rh := (Nine.side_spec light right (rev.parts right mid).1 last).2
  refine ⟨degree light left next,degree light right last,?_⟩
  intro R hl hr
  obtain ⟨u,hu,hU⟩ := not_disjoint_iff.mp hl
  obtain ⟨v,hv,hV⟩ := not_disjoint_iff.mp hr
  obtain ⟨a₁,b₁,h₁,p₁,le₁⟩ := lh u hU
  obtain ⟨a₂,b₂,h₂,p₂,le₂⟩ := rh v hV
  have central : Feasible N.real F _ _ o g := ⟨_,le_rfl,_,_,mid.rev⟩
  have link := bought hu hv (((p₁.add central).add p₂.rev).relax (show 0+o+0 ≤ L by omega))
  have free {u v a A Z} (w : Path N.real F u v a 0 A Z) : A ⊆ F := by
    have c : #(A \ F) ≤ 0 := by convert w.cost using 2; ext; simp
    exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (Nat.eq_zero_of_le_zero c))
  exact (((h₁.mono ((union_subset Subset.rfl (free left)).trans subset_union_left)).add link).add
    (h₂.mono ((union_subset Subset.rfl (free right)).trans subset_union_left)).rev).weaken (by linarith)

end WA.Exec.Four
