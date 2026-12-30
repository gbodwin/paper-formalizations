import OriginNetwork
set_option autoImplicit false
namespace Bridge.Clean.Origin
open Hop Hop.Core Distance Distance.Online Offline
variable {R : Type} {c : Scale R} {n p h T : Nat}

def D19 (n p h : Nat) :=
  ∀ (V : Type) (vs : List V) (G : V → V → Prop), vs.Nodup → vs.length=n →
    (∀ ⦃x y⦄, G x y → x∈vs ∧ y∈vs ∧ x≠y) →
    ∃ S : List (V × V), S.Nodup ∧ S.length≤p ∧
      (∀ e∈S, e.1∈vs ∧ e.2∈vs ∧ ∃ m, Travel G e.1 e.2 m) ∧
      ∀ ⦃x y m⦄, Travel G x y m → ∃ l, l≤h ∧ Travel (aug G S) x y l

theorem theorem48 (hn : 2≤n) (hp : 0<p) (test : D19 n p h)
    (a : OrdinaryInfinity n p T) : T≤8*(h*p) := by
  refine Offline.theorem48 hn hp ?_ a.1
  intro V vs G i j e
  obtain ⟨S,_,l,_,u⟩ := test V vs G i j e
  exact ⟨S,l,u⟩

def D20 (s : Scale R) (n p h : Nat) :=
  ∀ (G : Arcs) (f : Nat × Nat → R), G.Nodup → Within G (List.range n) →
    (∀ x y l, Path G x y l → ∃ m, Min (prices s f) G x y m) →
      ∃ S g, S.Nodup ∧ Within S (List.range n) ∧ S.length ≤ p ∧ Correct s G S f g ∧
      ∀ x∈List.range n, ∀ y∈List.range n, (∃ l, Path G x y l) →
        ∃ d k, k≤h ∧ AugMin s G S f g x y d k

theorem theorem49 (u : DenseScale c) (tr : Translations c) (hn : 2≤n)
    (b : D20 c n p h) (a : OrderedInfinity n p T) : T ≤ 15*(p*h) := by
  refine Strong.theorem49All u tr hn ?_ a.1
  intro G f i j pos
  obtain ⟨S,g,_,_,t,ok,r⟩ := b G f i j (fun _ _ _ w => pos.stable.attain w)
  refine ⟨S,g,t,ok,?_⟩
  intro x e y w z
  obtain ⟨d,k,q,v⟩ := r x e y w z
  obtain ⟨v,l,w,rfl⟩ := (AugMin.equiv ok).mp v
  exact ⟨l,k,q,w,v⟩

def orderK (n : Nat) := max 2 ((n-1).log2+1)

def CycleHypothesis := ∃ C N : Nat, ∀ n, N≤n →
  ∃ b, Strong.OrderedBound n (orderK n-1) b ∧ b^3 ≤ C*n^4*(orderK n)^3

theorem theorem31 (ext : CycleHypothesis) : ∃ C N : Nat, ∀ n T, N≤n → 0<n →
    OrderedInfinity n n T → T^3 ≤ C*n^4*(orderK n)^3 := by
  obtain ⟨C,N,f⟩ := ext
  refine ⟨2^3*C,N,?_⟩
  intro n T l hn a
  obtain ⟨b,t,q⟩ := f n l
  have u := Strong.theorem31Ordered hn (show 0<orderK n-1 by unfold orderK;omega) a.1 t
  calc
    _ ≤ (2*b)^3 := Nat.pow_le_pow_left u _
    _ = 2^3*b^3 := Nat.mul_pow _ _ _
    _ ≤ 2^3*(C*n^4*(orderK n)^3) := Nat.mul_le_mul_left _ q
    _ = _ := by ac_rfl

end Bridge.Clean.Origin
