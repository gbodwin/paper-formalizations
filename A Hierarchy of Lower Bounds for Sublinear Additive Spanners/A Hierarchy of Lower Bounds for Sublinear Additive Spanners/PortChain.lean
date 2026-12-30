import PortReverse
set_option autoImplicit false
open Hierarchy.Hop Hierarchy.Hop.Weighted
open scoped Classical
noncomputable section
namespace Ports
variable {W V Q U : Type} {K M l d N T : ℕ} {G : Weighted W} {J : Weighted V}
  {A : G.Cells K} {C : J.Cells M} {P : A.Queries l Q} {D : C.Queries l U}
  {q : Q} {r : U} {x y : W} {s : Bool}

namespace Copy
variable (E : Copy P q D r s)
theorem transfer (p : Chain P q d x y) (h : d≤K) :
    Chain D r d (E.put (turn s x y)) (E.put (turn s y x)) := by
  induction p generalizing s with
  | @leaf u v R g =>
    cases s
    · refine .leaf (reverse R g h E) ⟨fun _ => Nat.sub_le _ _,?_⟩
      rw [E.tag _ h,E.tag _ h];exact congrArg E.key g.2.symm
    refine .leaf (straight R h E) ⟨fun _ => g.1 _,?_⟩
    rw [E.tag _ h,E.tag _ h];exact congrArg E.key g.2
  | @node u v k hk R g _ ih =>
    cases s
    · refine .node hk (reverse R g h E) ⟨fun _ => Nat.sub_le _ _,?_⟩ ?_
      · rw [E.tag _ h,E.tag _ h];exact congrArg E.key g.2.symm
      intro i z j
      exact ih (2*l-i) (by omega) (by omega) E (by omega)
    refine .node hk (straight R h E) ⟨fun _ => g.1 _,?_⟩ ?_
    · rw [E.tag _ h,E.tag _ h];exact congrArg E.key g.2
    intro i z j
    exact ih i z j E (by omega)
end Copy
end Ports
end
