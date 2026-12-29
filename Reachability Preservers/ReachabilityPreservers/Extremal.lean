import ReachabilityPreservers.Pairwise
import ReachabilityPreservers.Deletion
namespace ReachabilityPreservers
open Finset Parabola

def rename {X Y : Type*} [DecidableEq Y] (f : X → Y) (G : Graph X) :=
  G.image (fun e => (f e.1,f e.2))

theorem rename_reach {X Y : Type*} [DecidableEq Y] {x y : X} {G : Graph X}
    (f : X → Y) (r : Reach G x y) : Reach (rename f G) (f x) (f y) := by
  induction r with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (mem_image.mpr ⟨_,h,rfl⟩)

variable {V : Type*} [Fintype V] {p s m : ℕ}

theorem lower_rp (hn : 0 < Fintype.card V) (h : Lower (Fintype.card V) p s m) :
    m ≤ RP V p s := by
  classical
  obtain ⟨U,S,G,P,u,su,ss,insideG,pair,pp,b⟩ := h
  let e := Fintype.equivOfCardEq ((Fintype.card_coe U).trans u)
  let g : V → Point := fun v => (e.symm v).val
  let x := Classical.choice (Fintype.card_pos_iff.mp hn)
  let f := fun v => if hv : v ∈ U then e ⟨v,hv⟩ else x
  have gf (v) (hv : v ∈ U) : g (f v) = v := by simp [g,f,hv]
  have inj (a b) (ha : a ∈ U) (hb : b ∈ U) (eq : f a = f b) : a = b :=
    (gf a ha).symm.trans ((congrArg g eq).trans (gf b hb))
  have pc : (rename f P).card = p := by
    rw [← pp]
    apply card_image_of_injOn
    intro a ha b hb eq
    obtain ⟨a1,a2⟩ := mem_product.mp (pair ha)
    obtain ⟨b1,b2⟩ := mem_product.mp (pair hb)
    obtain ⟨t,v⟩ := Prod.mk.inj eq
    exact Prod.ext (inj _ _ (su a1) (su b1) t) (inj _ _ a2 b2 v)
  have sc : (S.image f).card = s := by
    rw [← ss]
    exact card_image_of_injOn fun a ha b hb => inj a b (su ha) (su hb)
  have src (z) (hz : z ∈ rename f P) : z.1 ∈ S.image f := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨a.1,(mem_product.mp (pair ha)).1,rfl⟩
  obtain ⟨H,pr,le⟩ := rp_spec p s (rename f G) (rename f P) (S.image f) pc sc src
  apply le_trans _ (card_image_le.trans le : (rename g H).card ≤ _)
  apply b
  constructor
  · intro a ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    obtain ⟨t,ht,rfl⟩ := mem_image.mp (pr.1 hz)
    obtain ⟨l,r⟩ := mem_product.mp (insideG ht)
    simpa only [gf _ l,gf _ r,Prod.mk.eta] using ht
  · intro a ha r
    obtain ⟨l,u⟩ := mem_product.mp (pair ha)
    have z := pr.2 (f a.1,f a.2) (mem_image.mpr ⟨a,ha,rfl⟩) (rename_reach f r)
    have t := rename_reach g z
    change Reach _ (g (f a.1)) (g (f a.2)) at t
    rwa [gf _ (su l),gf _ u] at t

theorem theorem_thirteen (d : ℕ) (hd : 1 ≤ d) (hn : 2 ≤ Fintype.card V)
    (hp : 1 ≤ p) (cap : p ≤ Fintype.card V * Fintype.card V) :
    Fintype.card V ^ (2*d) * p ^ ((d-1)*(d+1)) ≤
      (Directions.loss (d-1) * RP V p (Fintype.card V))^(d*(d+1)) := by
  obtain ⟨m,h,b⟩ := Directions.theorem_five d hd hn hp cap
  exact b.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (lower_rp (by omega) h)) _)

theorem theorem_fifteen (hn : 2 ≤ Fintype.card V) (hp : 1 ≤ p) (hs : 1 ≤ s)
    (sn : s ≤ Fintype.card V) (cap : p ≤ s*Fintype.card V)
    (range : Fintype.card V ^ 4 * s^6 ≤ p^9) :
    Fintype.card V ^ 4 * p*s ≤ (180 * RP V p s)^5 := by
  obtain ⟨m,h,b⟩ := theorem_six hn hp hs sn cap range
  exact b.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (lower_rp (by omega) h)) _)

theorem capacities (P : Graph V) (S : Finset V) (src : ∀ p ∈ P, p.1 ∈ S) :
    S.card ≤ Fintype.card V ∧ P.card ≤ S.card*Fintype.card V := by
  classical
  refine ⟨card_le_univ _,?_⟩
  rw [← card_univ,← card_product]
  exact card_le_card fun p hp => mem_product.mpr ⟨src p hp,mem_univ _⟩

theorem literal_parameters :
    2^4 * (1:ℕ)^6 ≤ 5^9 ∧ ¬ ∃ (P : Graph (Fin 2)) (S : Finset (Fin 2)),
      P.card = 5 ∧ S.card = 1 ∧ ∀ p ∈ P, p.1 ∈ S := by
  refine ⟨by decide,?_⟩
  rintro ⟨P,S,h,_,_⟩
  have z := card_le_univ P
  simp [Fintype.card_prod,h] at z

theorem printed_height :
    ∃ n p s h r l : ℕ, 0 < n ∧ 0 < p ∧ 0 < s ∧ s ≤ n ∧ p ≤ s*n ∧
      n^4*s^6 ≤ p^9 ∧ h^2*p = n*s ∧ r^10*n^3 = (s*p)^3 ∧
      4*p ≤ n*s ∧ ¬4*r ≤ h ∧ l*r < h ∧ h ≤ (l+1)*r ∧ ¬3*l*r < h := by
  exact ⟨512,1024,512,16,8,1,by decide⟩

end ReachabilityPreservers
