import LinkSuccess
namespace GraphRegularity.Gate.Trial.Handoff
open Machine Addr Cost
variable {n r w j k κ U : ℕ} {τ ε : ℚ} {A : MatrixQ n} {g : Fin n → Fin n → Bool}
namespace Dispatch
variable {A B C : Type} {P : Box A C} {Q : Box B C} {z : C}
def choose (P : Box A C) (Q : Box B C) : Box (A ⊕ B) C where
  S := P.S ⊕ Q.S
  start
    | .inl x => .inl (P.start x)
    | .inr x => .inr (Q.start x)
  step
    | .inl s => (P.step s).map .inl
    | .inr s => (Q.step s).map .inr
  out
    | .inl s => P.out s
    | .inr s => Q.out s
theorem yes (Q : Box B C) {x : A} (h : P.Runs k x z) :
    (choose P Q).Runs k (.inl x) z := by
  obtain ⟨s,a,b,c⟩ := h
  have u := a.lift (g:=(choose P Q).step) Sum.inl (by intro i j e;simp only [choose,e,Option.map_some])
  exact ⟨_,u,by simp [choose,b],c⟩
theorem no (P : Box A C) {x : B} (h : Q.Runs k x z) :
    (choose P Q).Runs k (.inr x) z := by
  obtain ⟨s,a,b,c⟩ := h
  have u := a.lift (g:=(choose P Q).step) Sum.inr (by intro i j e;simp only [choose,e,Option.map_some])
  exact ⟨_,u,by simp [choose,b],c⟩
end Dispatch
end GraphRegularity.Gate.Trial.Handoff
