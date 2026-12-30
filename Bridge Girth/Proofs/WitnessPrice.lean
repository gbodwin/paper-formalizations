import RealEquiv
set_option autoImplicit false
namespace Bridge.Clean.Hop.Core
open Time.Nest.Scale
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p k T m d H : Nat} {r q a : P} {x y z u v w : V}
  {f : V → V} {l t b : List P} {c g h : List V}
open Cone
variable {X R : Type} {U : Units R}
variable {B : P × V → R} {C : P → V → V → R} {v₀ : P × V → Nat}


noncomputable def cumulative (E : Edge P V) (A : P → P → Prop) (s : Rows P V)
    (ps : List P) (n : Nat) (a : P × V) :=
  rate A ps n a.1 * ix E s a.1 a.2

theorem payEdge (D : Data E s ps vs) (e : NextEdge E q x z) :
    price (cumulative E A s ps vs.length) q x z = rate A ps vs.length q := by
  unfold price cumulative
  simp only [unit D e,Nat.mul_succ]; omega

theorem exactPrices (D : Data E s ps vs) (o : Strict A) (safe : Separated E A) :
    Realizes E (cumulative E A s ps vs.length) := by
  have up : increasing E (cumulative E A s ps vs.length) :=
    fun _ _ _ e => Nat.mul_lt_mul_of_pos_left (D.rise e.1) positive
  refine ⟨up,?_⟩
  intro r q x z y d m e g walk le
  obtain ⟨mx,my⟩ := D.sys.support e
  have mr : r ∈ ps := D.row _ mx
  have incl : ∀ ⦃u v c⦄, priced E (cumulative E A s ps vs.length) u v c →
      graph E A ps vs.length u v c := by
    rintro u v c ⟨a,h,rfl⟩; exact ⟨a,h,payEdge D h⟩
  have est := chain D (S := []) (fun _ _ _ h => edgeCost D o safe mr (incl h)) walk
  have rising := Nat.mul_lt_mul_of_pos_left (D.rise e)
    (show 0<rate A ps vs.length r from positive)
  rw [payEdge D g] at le
  unfold price cumulative at le
  simp only at le
  by_cases eq : q=r
  · exact eq
  rcases o.total _ _ eq with a|a
  · obtain ⟨j,h,b,_⟩ := est _ (.inr ⟨x,mx,Nat.le_refl _,.step .same a g.1⟩)
    have lo := Nat.mul_le_mul_left (rate A ps vs.length r) (readLow D safe my h)
    have p : 0 < rate A ps vs.length q := positive
    omega
  have high := costly (n := vs.length) o mr a
  have lo := Nat.mul_le_mul_left (rate A ps vs.length r) (show ix E s r y ≤ vs.length from Nat.le_of_lt (Time.Nest.room D my))
  omega

theorem realization {j M : Nat} (U : Units R) (sys : Feasible true n p p T)
    (hn : 0<n) (pb : 0<M) (space : n < M^j) :
    ∃ (P V : Type) (E : Edge P V) (s : Rows P V) (ps : List P) (vs : List V)
      (A : P → P → Prop), Data E s ps vs ∧ Strict A ∧ Separated E A ∧
      vs.length=n ∧ ps.length ≤ p+16*M*n ∧ T ≤ 4*j*s.length ∧
      ¬Blocked E ps vs ∧ ∃ B C, Realized U E s B C := by
  obtain ⟨_,⟨_,_,_,_,_,_,_,D,o,g,v,b,h⟩,share⟩ := replacement sys hn pb space
  have clear := (characterization D).mp ⟨_,exactPrices D o g⟩
  exact ⟨_,_,_,_,_,_,_,D,o,g,v,b,Nat.le_trans share (Nat.mul_le_mul_left _ h),
    clear,(realEquivalence D U).mpr clear⟩

theorem paperRange {j M : Nat} (g : Universal U n p H) (sys : Feasible true n p p T)
    (hn : 2≤n) (pb : 0<M) (space : n < M^j) (budget : M*n ≤ p) :
    T ≤ 144*j*H*p := linear sys (transfer g) hn pb space budget

end Bridge.Clean.Hop.Core
