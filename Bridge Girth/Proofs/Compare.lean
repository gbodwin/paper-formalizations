import Supports
set_option autoImplicit false
namespace Bridge.Clean
variable {P V : Type} {E : Edge P V} {s : Rows P V} {ps : List P} {vs : List V}
  {n p k T I A h d c : Nat}

theorem sampleInfinite (data : Data E s ps vs) (free : Free E All k)
    (few : 2*(c+1)*(catalog s (unbridged E p)).length ≤
      (c+1)^(2*(k+1))*s.length) :
    ∃ u : Rows P V, u.Sublist s ∧ Data (restrict E (inc u)) u ps vs ∧
      Free (restrict E (inc u)) All p ∧ s.length ≤ 2*(c+1)*u.length := by
  have big := masksLarge data.nd (good := unbridged E p)
    (fun _ sublist bad => data.largeBridge free sublist bad)
  obtain ⟨u,us,ok,size⟩ := fewMasks (c := c) data.nd (masksCover (unbridgedEmpty E p) s)
    big (by simpa only [masks,List.length_map] using few)
  exact ⟨u,us,data.subsetRows us,ok,size⟩

theorem infiniteBound (data : Data E s ps vs) (free : Free E All k)
    (np : ps.length = p) (nv : vs.length = n) (best : InfiniteMax false n p I)
    (few : 2*(c+1)*(catalog s (unbridged E p)).length ≤
      (c+1)^(2*(k+1))*s.length) : s.length ≤ 2*(c+1)*I := by
  obtain ⟨u,_,d,f,bound⟩ := sampleInfinite data free few
  have low := best.2 u.length ⟨_,_,_,All,_,_,_,rfl,d,f,np,nv,rfl⟩
  exact Nat.le_trans bound (Nat.mul_le_mul_left _ low)

/-- When n ≤ 2^k, even a fixed polynomial times the mass in distinct
minimal bridge supports can be tolerated. No preserver premise is used. -/
theorem polyComparison (data : Data E s ps vs) (free : Free E All k)
    (np : ps.length = p) (nv : vs.length = n) (size : s.length = T)
    (opt : Maximum false n p k T) (best : InfiniteMax false n p I)
    (log : n ≤ 2^k) (j : Nat) (pj : 0 < j)
    (few : (catalog s (unbridged E p)).length ≤ T * n^(2*j)) :
    I ≤ T ∧ T ≤ 2*(2^j)*I := by
  refine ⟨opt.2 _ (feasibleForever best.1 k),?_⟩
  let B := 2^j
  have two : 2 ≤ B := Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) pj
  have power : n^(2*j) ≤ B^(2*k) := by
    have le := Nat.pow_le_pow_left log (2*j)
    unfold B
    rw [← Nat.pow_mul,show k*(2*j) = j*(2*k) by ac_rfl,Nat.pow_mul 2 j] at le
    exact le
  have c : B-1+1 = B := by omega
  have estimate : 2*(B-1+1)*(catalog s (unbridged E p)).length ≤
      (B-1+1)^(2*(k+1))*s.length := by
    rw [c,Nat.mul_add,Nat.mul_one,Nat.pow_add,Nat.pow_two,size]
    apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right B two)
      (Nat.le_trans few (Nat.mul_le_mul_left T power)))
    exact Nat.le_of_eq (by ac_rfl)
  have z := infiniteBound data free np nv best estimate
  rw [c,size] at z
  exact z

theorem lowerInfinite (opt : Maximum false n p k T) (best : InfiniteMax false n p I) : I ≤ T :=
  opt.2 _ (feasibleForever best.1 k)

/-- Explicit contrapositive, uniform over every realization of the optimum. -/
theorem manySupports (data : Data E s ps vs) (free : Free E All k)
    (np : ps.length = p) (nv : vs.length = n) (size : s.length = T)
    (opt : Maximum false n p k T) (best : InfiniteMax false n p I)
    (log : n ≤ 2^k) (j : Nat) (pj : 0 < j) (gap : 2*(2^j)*I < T) :
    T*n^(2*j) < (catalog s (unbridged E p)).length :=
  Nat.lt_of_not_ge fun f => Nat.not_le_of_lt gap
    (polyComparison data free np nv size opt best log j pj f).2

/-- Fixed stretch 2 with no assumption about scaling between demand
budgets. For large original average the additional forward conflicts
are necessary in this criterion. -/
theorem peelComparison {K : Nat} (data : Data E s ps vs) (free : Free E All k)
    (np : ps.length = p) (nv : vs.length = n) (size : s.length = T)
    (opt : Maximum false n p k T) (best : InfiniteMax false n p I)
    (hk : 2 ≤ k) (hn : 2 ≤ n) (hp : 0 < p) (room : p ≤ n*n)
    (cap : Preserver n p 2 1 (K*I)) (ph : 0 < h) (pd : 0 < d)
    (small : 2*(residual E s k (2*span T p 1+1) h d).length ≤ T) :
    I ≤ T ∧ T ≤ 36*(d*h)*(K*I) := by
  have z := data.peelCharge free hk hn hp room (Nat.le_of_eq nv) (Nat.le_of_eq np)
    (Nat.le_of_eq size) cap (g := 2*span T p 1+1) (by omega) ph pd
  refine ⟨lowerInfinite opt best,?_⟩
  rw [show 36=2*18 by rfl,Nat.mul_assoc 2 18,Nat.mul_assoc 2 (18*(d*h))]
  omega

end Bridge.Clean
