import AcyclicCore
set_option autoImplicit false
namespace Bridge.Clean.Hop.Core
open Time.Nest.Scale
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p k T m d H : Nat} {r q a : P} {x y z u v w : V}
  {f : V → V} {l t b : List P} {c g h : List V}
open Cone
variable {X R : Type} {U : Units R}
variable {B : P × V → R} {C : P → V → V → R} {v₀ : P × V → Nat}
variable {M N : P → Prop} {rank : V → Nat}


theorem dagKeep (D : Data E s ps vs) (o : Strict A) (sep : Separated E A) :
    ∃ K : P → V → Prop, DAG (restrict E K) ∧ Separated (restrict E K) A ∧
      s.length ≤ (retained s K).length + (vs.length-1) := by
  obtain ⟨rank,inj⟩ := ranking vs
  let K := stays E A vs rank
  refine ⟨K,acyclic D o sep inj,?_,?_⟩
  · intro r x y e w
    apply sep e.1
    clear e
    induction w with
    | same => exact .same
    | step _ pr a ih => exact .step ih pr a.1
  have cut := part s (fun z => K z.1 z.2)
  have bound := budget D o sep rank
  change count s (fun z => ¬K z.1 z.2) ≤ _ at bound
  change s.length ≤ count s (fun z => K z.1 z.2)+_
  omega

theorem twoCuts (D : Data E s ps vs) (o : Strict A) (free : ∀ k, Free E A k) :
    ∃ (t : List P) (K : P → V → Prop), t.length ≤ vs.length-1 ∧
      DAG (restrict (leftOver E t) K) ∧ Separated (restrict (leftOver E t) K) A ∧
      (retained s (fun r _ => r ∉ t)).length ≤
        (retained (retained s (fun r _ => r ∉ t)) K).length + (vs.length-1) := by
  obtain ⟨t,b,sep⟩ := retire D o free
  obtain ⟨K,g,h,le⟩ := dagKeep (D.filtered (fun r _ => r ∉ t)) o sep
  exact ⟨t,K,b,g,h,le⟩

theorem dagReplacement {j M : Nat} (U : Units R) (sys : Feasible true n p p T)
    (hn : 0<n) (pb : 0<M) (space : n < M^j) :
    ∃ (P V : Type) (E : Edge P V) (s : Rows P V) (ps : List P) (vs : List V)
      (A : P → P → Prop), Data E s ps vs ∧ Strict A ∧ Separated E A ∧ DAG E ∧
      vs.length=n ∧ ps.length ≤ p+16*M*n ∧ T ≤ 4*j*(s.length+(n-1)) ∧
      ¬Blocked E ps vs ∧ ∃ B C, Realized U E s B C := by
  obtain ⟨_,⟨_,_,_,_,_,_,_,D,o,g,rfl,b,h⟩,share⟩ := replacement sys hn pb space
  obtain ⟨K,dag,sep,le⟩ := dagKeep D o g
  have dt := D.filtered K
  have clear := (characterization dt).mp ⟨_,exactPrices dt o sep⟩
  exact ⟨_,_,_,_,_,_,_,dt,o,sep,dag,rfl,b,Nat.le_trans share
    (Nat.mul_le_mul_left _ (Nat.le_trans h le)),clear,(realEquivalence dt U).mpr clear⟩

end Bridge.Clean.Hop.Core
