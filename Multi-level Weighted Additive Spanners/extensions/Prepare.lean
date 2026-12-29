import Gifts
import Coin
namespace MLWAS.Continuous.Original
open Finset Pack
open scoped Classical
noncomputable section

variable {V : Type} {G : MLWAS.Graph V} {H K : Edges V} {x y z : V}
 {c m r a : ℕ} {d : ℝ}

def lift (G : MLWAS.Graph V) : Graph V where
  E := G.E
  W := G.W
  w e := G.w e
  pos := by positivity
  loopless := G.loopless
  bounds e h := ⟨by exact_mod_cast (G.bounds e h).1,by exact_mod_cast (G.bounds e h).2⟩

theorem lift_walk {t : ℕ} (w : MLWAS.Walk G H x y t) : Walk (lift G) H x y t := by
  induction w with
  | nil => rw [Nat.cast_zero]; exact .nil _
  | cons e _ ih => rw [Nat.cast_add]; exact .cons e ih

theorem unlift (w : Walk (lift G) H x y d) : ∃ t : ℕ, MLWAS.Walk G H x y t ∧ d = t := by
  induction w with
  | nil => exact ⟨_,.nil _,by simp⟩
  | cons e _ ih =>
    obtain ⟨_,q,rfl⟩ := ih
    exact ⟨_,.cons e q,by rw [Nat.cast_add]; rfl⟩

variable [Fintype V]

theorem gift_ready (pos : 0 < m) (size : Fintype.card V ≤ r*m)
    (sh : Short (lift G) G.E x y d) (gift : Gift (lift G) H x y d m)
    (sub : H ⊆ K) : Coin.Ready G K r x y := by
  rcases gift with w|⟨A,B,sa,sb,join⟩
  · obtain ⟨_,q,rfl⟩ := unlift w
    exact Or.inl fun _ _ t => Or.inl ⟨_,q.mono sub,by exact_mod_cast sh _ (lift_walk t)⟩
  refine Or.inr ⟨A,B,⟨pos.trans_le sa,size.trans (Nat.mul_le_mul_left r sa)⟩,
    ⟨pos.trans_le sb,size.trans (Nat.mul_le_mul_left r sb)⟩,?_⟩
  intro T ha hb t w
  obtain ⟨u,hu,uA⟩ := not_disjoint_iff.mp ha
  obtain ⟨v,hv,vB⟩ := not_disjoint_iff.mp hb
  obtain ⟨_,_,_,_,_,p,q,s,eq,e,f⟩ := join _ uA _ vB
  obtain ⟨_,p',rfl⟩ := unlift p
  obtain ⟨_,q',rfl⟩ := unlift q
  obtain ⟨_,s',rfl⟩ := unlift s
  have l := eq.le.trans (sh _ (lift_walk w))
  exact Or.inr ⟨_,hu,_,hv,_,_,_,_,_,p'.mono sub,q',s'.mono sub,by exact_mod_cast l,
    by rw [Sym2.eq_swap]; exact sub e,by rw [Sym2.eq_swap]; exact sub f⟩

theorem prep_step (sub : H ⊆ G.E) (li : Light (lift G) H c)
    (pos : 0 < c) (size : Fintype.card V ≤ r*(max 1 a*c)) (x y : V) :
    ∃ J ⊆ G.E, J.card ≤ 6*a ∧ ∀ K, H ∪ J ⊆ K → Coin.Ready G K r x y := by
  by_cases ex : ∃ t, Walk (lift G) G.E x y t
  · obtain ⟨d,p,sh⟩ := shortest Subset.rfl ex
    let D : Trip (lift G) := ⟨_,_,d,p,sh⟩
    obtain ⟨_,_,q⟩ := counted_trip D H
    obtain ⟨J,s,b,g⟩ := package_pair sub li q sh a
    exact ⟨J,s,b,fun _ k => gift_ready (Nat.mul_pos (lt_max_of_lt_left one_pos) pos) size sh g k⟩
  exact ⟨∅,empty_subset _,by simp,fun _ _ => Or.inl fun _ _ w => (ex ⟨_,lift_walk w⟩).elim⟩

theorem scan (sub : H ⊆ G.E) (li : Light (lift G) H c) (pos : 0 < c)
    (size : Fintype.card V ≤ r*(max 1 a*c)) (P : Finset (V × V)) :
    ∃ K ⊆ G.E, H ⊆ K ∧ K.card ≤ H.card + P.card*(6*a) ∧
      ∀ e ∈ P, Coin.Ready G K r e.1 e.2 := by
  induction P using Finset.induction_on generalizing H with
  | empty => exact ⟨H,sub,Subset.rfl,by simp,by simp⟩
  | @insert e P ne ih =>
    obtain ⟨J,s,b,u⟩ := prep_step sub li pos size e.1 e.2
    have li' : Light (lift G) (H ∪ J) c := by
      intro x y m no
      obtain ⟨A,sz,h⟩ := li x y m (fun a => no (mem_union_left _ a))
      exact ⟨A,sz,fun z hz => ⟨mem_union_left _ (h z hz).1,(h z hz).2⟩⟩
    obtain ⟨K,sk,k,sz,t⟩ := ih (union_subset sub s) li'
    refine ⟨K,sk,Subset.trans subset_union_left k,?_,?_⟩
    · rw [card_insert_of_notMem ne,Nat.add_mul,one_mul]
      have := card_union_le H J
      omega
    · intro f hf
      rcases mem_insert.mp hf with rfl|m
      · exact u K k
      exact t _ m

end
end MLWAS.Continuous.Original
