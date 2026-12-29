import LearnMachine
import CompactStrong
import WFull
namespace GraphRegularity.Gate.Trial
open Addr Machine
structure Box (A B : Type) where
  S : Type
  start : A → S
  step : S → Option S
  out : S → Option B
namespace Box
variable {A B C D E Z : Type} {P : Box A B} {Q : Box B C} {k l : ℕ} {x : A} {y : B} {z : C}
def Runs (P : Box A B) (k : ℕ) (x : A) (y : B) :=
  ∃ s, Within P.step k (P.start x) s ∧ P.step s = none ∧ P.out s = some y
theorem Runs.mono (h : P.Runs k x y) (a : k ≤ l) : P.Runs l x y := by
  obtain ⟨s,u,v,w⟩ := h
  exact ⟨s,u.mono a,v,w⟩
def seq (P : Box A B) (Q : Box B C) : Box A C where
  S := P.S ⊕ Q.S
  start x := .inl (P.start x)
  step
    | .inl s => match P.step s with
      | some t => some (.inl t)
      | none => (P.out s).map fun y => .inr (Q.start y)
    | .inr s => (Q.step s).map .inr
  out
    | .inl _ => none
    | .inr s => Q.out s
infixr:55 " ▷▷ " => seq
def join (k l : ℕ) := k+(l+1)
theorem Runs.seqT (p : P.Runs k x y) (q : Q.Runs l y z) : (P ▷▷ Q).Runs (join k l) x z := by
  obtain ⟨s,u,v,a⟩ := p
  obtain ⟨t,g,h,b⟩ := q
  have i := u.lift (g:=(P ▷▷ Q).step) Sum.inl (by intro i j e;simp only [seq,e])
  have j := g.lift (g:=(P ▷▷ Q).step) Sum.inr (by intro i j e;simp only [seq,e,Option.map_some])
  exact ⟨Sum.inr t,i.trans (.cons (by simp [seq,v,a]) j),by simp [seq,h],b⟩

/-- Carry inactive stacks through one subroutine. The connection maps in this
development only route disjoint fields and empty stacks or finite flags. -/
def route (P : Box A B) (f : D → A × Z) (g : B → Z → E) : Box D E where
  S := P.S × Z
  start d := (P.start (f d).1,(f d).2)
  step v := (P.step v.1).map (fun s => (s,v.2))
  out v := (P.out v.1).map (fun b => g b v.2)
theorem Runs.routeT (p : P.Runs k x y) {f : D → A × Z} {g : B → Z → E}
    (d : D) (u : Z) (e : f d = (x,u)) : (P.route f g).Runs k d (g y u) := by
  obtain ⟨s,t,h,a⟩ := p
  have v := t.lift (g:=(P.route f g).step) (fun i => (i,u))
    (by intro i j b;simp only [route,b,Option.map_some])
  exact ⟨(s,u),by simpa [route,e] using v,by simp [route,h],by simp [route,a]⟩

def carry (P : Box A B) (Z : Type) := P.route (id : A × Z → A × Z) Prod.mk
theorem Runs.keep (p : P.Runs k x y) (u : Z) : (P.carry Z).Runs k (x,u) (y,u) :=
  p.routeT (f:=id) (g:=Prod.mk) _ u rfl
end Box
abbrev File := ℕ × Store × Grid × Store
def exec (a : Cmd) : Box File File where
  S := S
  start x := .go [a] (fresh x.1) ⟨x.2.1,x.2.2.1,x.2.2.2⟩ []
  step := Addr.step
  out
    | .go [] r e [] => some (r .size,e.mem,e.grid,e.out)
    | _ => none
theorem execT {n k : ℕ} {a : Cmd} {m t y : Store} {g : Grid}
    (h : Addr.Runs a k (fresh n) ⟨m,g,t⟩ [] (fresh n) ⟨m,g,y⟩ []) :
    (exec a).Runs k (n,m,g,t) (n,m,g,y) := ⟨_,h [],rfl,rfl⟩
end GraphRegularity.Gate.Trial
