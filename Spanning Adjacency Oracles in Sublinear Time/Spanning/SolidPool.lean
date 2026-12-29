import Spanning.SolidRegular
import Spanning.PoolMass

namespace Spanning.Lower.Exposure.Connected
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {s h : ℕ}

noncomputable def ordinary (V : Type) [Fintype V] (s : ℕ) :=
  solidSet (pool V s)

theorem slice (sz : Fintype.card V = 2*h) (a b : PortPair V s) :
    part (ordinary V s) (reply a) b = law a b h false := by
  unfold ordinary law restricted
  rw [show cloud {(a,b)} a b h false = part (pool V s) (reply a) b from
    (Exposure.slice sz a b).symm]
  ext w
  rw [part,mem_filter,in_solid,in_solid,part,mem_filter]
  tauto

theorem nonloop (sz : Fintype.card V = 2*h) (hp : 5 ≤ h) (a : PortPair V s) :
    7*(ordinary V s).card ≤ 8*(good (ordinary V s) (reply a) (fresh {a.1} s)).card := by
  let S := ordinary V s
  let F := fresh {a.1} s
  let B := bad S (reply a) F
  let U : Finset (PortPair V s) := ({a.1} : Finset V) ×ˢ univ
  let D : Finset (Move V s) := B.sigma fun _ => F
  have pu : 0 < U.card := card_pos.mpr ⟨a,mem_product.mpr ⟨mem_singleton_self _,mem_univ _⟩⟩
  have bound : 8*U.card ≤ F.card := by
    unfold F fresh U
    rw [card_product,card_product,card_sdiff_of_subset (subset_univ _),card_singleton,
      @card_univ V _,sz,one_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have ne (x : Move V s) (m : x ∈ D) : a ≠ x.2 := by
    have t : x.2 ∈ F := (mem_sigma.mp m).2
    exact fun e => mem_fresh.mp t (mem_singleton.mpr (congrArg Prod.fst e.symm))
  have high : D.card ≤ (S ×ˢ U).card := by
    apply card_le_card_of_injOn (encode a)
    · intro x m
      obtain ⟨hw,hr⟩ := mem_filter.mp (mem_sigma.mp m).1
      obtain ⟨old,sol⟩ := in_solid.mp hw
      have same : (reply a x.1).1 = a.1 := by
        by_contra no
        exact hr (mem_fresh.mpr (fun z => no (mem_singleton.mp z)))
      refine mem_product.mpr ⟨?_,mem_product.mpr ⟨mem_singleton.mpr same,mem_univ _⟩⟩
      refine in_solid.mpr ⟨in_pool.mpr ((in_pool (w := x.1)).mp old),?_⟩
      change (x.1.M.swapReply a x.2).Solid
      by_contra bad
      obtain ⟨f,d,_⟩ := x.1.M.witness sol (ne x m) bad
      exact d (congrArg f same.symm)
    · intro x mx y my e
      have eq := congrArg (decode a) e
      rwa [inverse (ne x mx),inverse (ne y my)] at eq
  unfold D at high
  rw [card_sigma,sum_const,nsmul_eq_mul,Nat.cast_id,card_product] at high
  have rare : 8*B.card ≤ S.card := by
    apply Nat.le_of_mul_le_mul_right _ pu
    linarith [Nat.mul_le_mul_left B.card bound]
  have t : (good S (reply a) F).card + B.card = S.card := split S (reply a) F
  change 7*S.card ≤ 8*(good S (reply a) F).card
  omega

end Spanning.Lower.Exposure.Connected
