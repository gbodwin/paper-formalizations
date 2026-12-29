import DegreePay
import AlignThree
namespace DynamicSpanners.Density
open Regroup Regroup.Link Restore Finset
variable {V : Type*} [LinearOrder V] [Fintype V]

def views (G : Graph V) (w : Bank V) (K : ℕ) : Book V :=
  (univ.image fun u => (u,out G u)) ∪ panels K w

theorem budget {G : Graph V} {w : Bank V} {K : ℕ} (kp : 0<K) (ok : w.ok) :
    (views G w K).card ≤ 2*Fintype.card V + 2*w.graph.card/K := by
  have a := Nat.div_le_div_right (c:=K) (fitted ok kp).2
  rw [Nat.mul_div_cancel _ kp,Nat.add_comm (Fintype.card V*K),Nat.add_mul_div_right _ _ kp] at a
  apply (card_union_le ..).trans
  apply (Nat.add_le_add (card_image_le.trans (card_univ (α:=V)).le) a).trans
  omega

theorem safe {G : Graph V} {w : Bank V} {K k : ℕ} (kp : 0<K) (ok : w.ok)
    (eq : w.graph = extra k G) (S : Finset V) :
    Sub (emit w.graph (views G w K) S) G ∧ Sub (Align.image3 w.graph (views G w K) S) G := by
  have sub : w.graph ⊆ G := by rw [eq];exact sdiff_subset
  have sp : Sub (spokes S (views G w K)) G := by
    have one {x y : V} (a : (x,y) ∈ spokes S (views G w K)) : Adj G x y := by
      obtain ⟨⟨u,X⟩,m,b⟩ := mem_biUnion.mp a
      obtain ⟨z,n,e⟩ := mem_image.mp b
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      have zX : z ∈ X := (mem_inter.mp (first_sub _ _ n)).1
      rcases mem_union.mp m with t|t
      · obtain ⟨v,_,h⟩ := mem_image.mp t
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        exact .inl (mem_filter.mp zX).2
      · exact Sub.of_subset sub (((fitted ok kp).1 _ _).mpr ⟨X,t,zX⟩)
    exact fun _ _ m => m.elim one fun a => (one a).rev
  constructor <;> apply sub_union sp <;> apply Sub.of_subset <;>
    exact biUnion_subset.mpr fun p _ => (pick_sub _).trans ((filter_subset ..).trans sub)

theorem marked {G : Graph V} {w : Bank V} {k K : ℕ} {S : Finset V} {x y : V}
    (ok : w.ok) (eq : w.graph = extra k G) (dk : k<K)
    (hit : Hit k (views G w K) S) (e : (x,y) ∈ G) (m : ¬ Adj (reserve k G) x y) :
    (x,y) ∈ w.graph ∧ (∃ i, label (views G w K) S x y i) ∧
      (∃ j, label (views G w K) S y x j) := by
  obtain ⟨p,l,b⟩ := heavy e m
  have mark {u v : V} {X : Finset V} (a : (u,X) ∈ views G w K) (t : v ∈ X) (h : k<X.card) :
      ∃ i, label (views G w K) S u v i := by
    have pos : (lamp S X).Nonempty := by
      rw [←card_pos,lamp,first_size]
      exact lt_min (by decide) (card_pos.mpr (hit _ a h))
    obtain ⟨i,g⟩ := pos
    exact ⟨i,X,a,t,g⟩
  rw [←eq] at p
  refine ⟨p,mark (mem_union_left _ (mem_image.mpr ⟨x,mem_univ _,rfl⟩))
    (mem_filter.mpr ⟨mem_univ _,e⟩) l,?_⟩
  obtain ⟨X,a,v,f⟩ := incidence ok dk (show Adj w.graph y x from .inr p)
  have sub : out (rev (extra k G)) y ⊆ nbr w.graph y := by
    rw [eq]
    exact fun z h => mem_nbr.mpr (.inr (rev_eq.mp (mem_filter.mp h).2))
  exact mark (mem_union_right _ a) v (f (lt_of_lt_of_le b (card_le_card sub)))
end DynamicSpanners.Density
