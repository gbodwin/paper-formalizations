import TrialWire
namespace GraphRegularity.Gate.Trial.Box
variable {A B C : Type} {k : ℕ} {x : A}
def branch (P : Box A B) (Q : Box A C) : Box (Bool × A) (B ⊕ C) where
  S := P.S ⊕ Q.S
  start a := if a.1 then .inl (P.start a.2) else .inr (Q.start a.2)
  step
    | .inl s => (P.step s).map .inl
    | .inr s => (Q.step s).map .inr
  out
    | .inl s => (P.out s).map .inl
    | .inr s => (Q.out s).map .inr
theorem Runs.yes {P : Box A B} (Q : Box A C) {y : B} (h : P.Runs k x y) :
    (P.branch Q).Runs k (true,x) (.inl y) := by
  obtain ⟨s,a,b,c⟩ := h
  have u := a.lift (g:=(P.branch Q).step) Sum.inl (by intro i j e;simp only [branch,e,Option.map_some])
  exact ⟨_,u,by simp [branch,b],by simp [branch,c]⟩
theorem Runs.no (P : Box A B) {Q : Box A C} {y : C} (h : Q.Runs k x y) :
    (P.branch Q).Runs k (false,x) (.inr y) := by
  obtain ⟨s,a,b,c⟩ := h
  have u := a.lift (g:=(P.branch Q).step) Sum.inr (by intro i j e;simp only [branch,e,Option.map_some])
  exact ⟨_,u,by simp [branch,b],by simp [branch,c]⟩
end GraphRegularity.Gate.Trial.Box
