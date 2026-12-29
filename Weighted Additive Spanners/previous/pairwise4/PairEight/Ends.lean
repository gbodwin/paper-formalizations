import PairEight.Front
open Finset
namespace WA.Exec.Nine
variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} {F A : Ed V}
  {x y : V} {i j d : ℕ} {a : ℝ} {Z : Finset V}
local notation "n" => Fintype.card V

theorem near_iff {r : V} : r ∈ Pair.around F Z ↔ ∃ v ∈ Z, s(v,r) ∈ F := by
  simp [Pair.around]

theorem side_spec (light : Light G F d) (p : Path G F x y a j A Z)
    (t : Tight G x y a) (next : ∃ v, s(y,v) ∈ G.E ∧ s(y,v) ∉ F) :
    (j+1)*d ≤ 6*#(Pair.around F Z) ∧
    ∀ r ∈ Pair.around F Z, ∃ b c, Can G (F ∪ A) x r b ∧ Feasible G F r y j c ∧
      b+c ≤ a+2*G.W := by
  constructor
  · by_cases h : j = 0
    · obtain ⟨v,e,miss⟩ := next
      obtain ⟨R,sz,adj⟩ := light.2 y v e miss
      have sub : R ⊆ Pair.around F Z :=
        fun _ hr => near_iff.mpr ⟨y,p.ends.2,(adj _ hr).1⟩
      simp only [h,zero_add,one_mul]
      have := card_le_card sub
      omega
    have eq : Pair.around F Z = WA.around F Z := by ext; rw [near_iff,mem_around]
    rw [eq]
    have sz := theorem5 light p t
    have le := Nat.mul_le_mul_right d (by omega : j+1 ≤ j+j)
    rw [add_mul j j] at le
    omega
  intro r hr
  obtain ⟨v,hv,e⟩ := near_iff.mp hr
  obtain ⟨_,_,_,_,_,_,_,_,ll,lr,eb,ej,ea,_⟩ := p.cut hv
  have f := (Path.single (F := F) (light.1 e)).rev.append lr
  rw [show miss F s(v,r) = 0 by simp [miss,e],zero_add] at f
  exact ⟨_,_,(ll.use (by intro a ha; apply mem_union_right; rw [ea]; simp [ha])).add
    (Can.edge (light.1 e) (mem_union_left _ e)),⟨_,by omega,_,_,f⟩,by linarith [G.bound _ (light.1 e)]⟩

structure Order (V : Type) where
  edges : Ed V
  lhs : Finset V
  rhs : Finset V

def ends (F : Ed V) (x y : V) (A : Ed V) (j : ℕ) : Order V :=
  let l := front F n x A j
  let r := front F n y l.rest j
  ⟨(l.paid ∪ r.paid) \ F,Pair.around F l.nodes,Pair.around F r.nodes⟩

/-- Each end contains exactly j omissions of the very same input path.
The suffix is read from the opposite endpoint after removing the prefix. -/
theorem two_cuts (p : Path G F x y a i A Z) (t : Tight G x y a) (h : 2*j < i) :
    let l := front F n x A j
    Cut G F x y a i j A l ∧
    ∃ b m, Cut G F y l.tip b m j l.rest (front F n y l.rest j) ∧ i = j+m ∧
      #(ends F x y A j).edges = 2*j ∧ (ends F x y A j).edges ⊆ A \ F := by
  let l := front F n x A j
  let r := front F n y l.rest j
  have first := front_spec p t (show j < i by omega) (card_le_univ _)
  refine ⟨first,?_⟩
  obtain ⟨b,c,m,U,left,q,eq,ei,ea,_⟩ := first
  rw [eq] at t
  have rev : Tight G y l.tip c := fun _ w => (t.parts left q).2 _ w.rev
  have last := front_spec q.rev rev (show j < m by omega) (card_le_univ _)
  refine ⟨c,m,last,ei,?_⟩
  obtain ⟨f,g,o,T,right,mid,ec,em,er,_⟩ := last
  change A = l.paid ∪ l.rest at ea
  change l.rest = r.paid ∪ r.rest at er
  have all : A = (l.paid ∪ r.paid) ∪ r.rest := by rw [ea,er,union_assoc]
  let D := (l.paid ∪ r.paid) \ F
  change #D = 2*j ∧ D ⊆ A \ F
  have sz : #D ≤ 2*j := by
    unfold D
    rw [union_sdiff_distrib]
    have ll : #(l.paid \ F) ≤ j := by convert left.cost using 2; ext; simp [l]
    have rr : #(r.paid \ F) ≤ j := by convert right.cost using 2; ext; simp [l,r]
    exact (card_union_le ..).trans ((Nat.add_le_add ll rr).trans (by omega))
  have cost : #(A \ F) = i := by
    convert p.exactCost (by rw [eq]; exact t) using 2; ext; simp
  have le : i ≤ #D + o := by
    rw [← cost,all,union_sdiff_distrib]
    apply (card_union_le ..).trans
    have hm : #(r.rest \ F) ≤ o := by convert mid.cost using 2; ext; simp [r,l]
    exact Nat.add_le_add le_rfl hm
  refine ⟨by omega,?_⟩
  rw [all]
  exact sdiff_subset_sdiff subset_union_left Subset.rfl

end WA.Exec.Nine
