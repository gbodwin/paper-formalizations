import HopWindow
set_option autoImplicit false
namespace Bridge.Clean.Hop
open Dye
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p k T m L H i j c : Nat} {r q a : P} {x y z : V}

variable {J : Graph V}

/-- Equality forces every tight trip into consecutive edges of the designated
row, in order. J can be just the edges of the individual competitor. -/
theorem rigid (D : Data E s ps vs) (o : Strict A) (safe : Separated E A)
    (mem : r ∈ ps) (inside : ∀ ⦃x y c⦄, J x y c → graph E A ps vs.length x y c)
    (t : Trip J x y c m) (h : Low E A s vs.length r i x)
    (my : inc s r y)
    (price : rate A ps vs.length r * i + c ≤ rate A ps vs.length r * ix E s r y) :
    i + m = ix E s r y ∧
    Trip (fun u v d => J u v d ∧ NextEdge E r u v ∧ d=rate A ps vs.length r) x y c m := by
  induction t generalizing i with
  | stay =>
    have a := readLow D safe my h
    have b := Nat.le_of_mul_le_mul_left price positive
    exact ⟨by omega,.stay _⟩
  | @go x z y a b k e t ih =>
    let W := rate A ps vs.length r
    have comp : Trip (graph E A ps vs.length) z y b k := by
      clear ih e price h my
      induction t with
      | stay => exact .stay _
      | go ed _ rec => exact .go (inside ed) rec
    have suffix : ∀ j, Low E A s vs.length r j z →
        W * ix E s r y ≤ W*j + b := by
      intro j lo
      obtain ⟨q,l,le,_⟩ := chain (S := []) D (fun _ _ _ => edgeCost D o safe mem) comp j lo
      exact Nat.le_trans (Nat.mul_le_mul_left _ (readLow D safe my l)) le
    change W*i + (a+b) ≤ W*ix E s r y at price
    obtain ⟨q,step,eq⟩ := inside e
    subst a
    by_cases same : q=r
    · subst q
      obtain ⟨mx,mz⟩ := D.sys.support step.1
      have a := readLow D safe mx h
      have le := Nat.mul_le_mul_left W a
      have val := suffix _ (start mz)
      have u := unit D step
      rw [u,Nat.mul_succ] at val
      change W*i+(W+b) ≤ W*ix E s r y at price
      have eq := Nat.eq_of_mul_eq_mul_left (show 0<W from positive)
        (show W*i = W*ix E s r x by omega)
      obtain ⟨len,path⟩ := ih (start mz) my
        (show W*ix E s r z+b ≤ W*ix E s r y by rw [u,Nat.mul_succ]; omega)
      exact ⟨by omega,.go ⟨e,step,rfl⟩ path⟩
    rcases o.total _ _ same with prior|late
    · have zlow : Low E A s vs.length r i z := by
        rcases h with high|⟨v,mv,l,g⟩
        · exact .inl high
        exact .inr ⟨v,mv,l,.step g prior step.1⟩
      have := suffix i zlow
      have := positive (A := A) (ps := ps) (n := vs.length) (r := q)
      omega
    have hi : W * vs.length < rate A ps vs.length q := costly o mem late
    have low : W * ix E s r y ≤ W * vs.length :=
      Nat.mul_le_mul_left _ (Nat.le_of_lt (Time.Nest.room D my))
    omega

end Bridge.Clean.Hop
