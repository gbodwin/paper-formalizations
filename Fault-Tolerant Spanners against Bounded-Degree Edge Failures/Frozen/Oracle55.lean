prelude
import Separate55
import Bound55
namespace Separate55
open JointCover
variable {V E : Type} [DecidableEq V] [DecidableEq E]
  {g : E → V × V} {G : List E} {vs : List V} {k D : Nat} {a : V × V} {c : E → Int} {f : Int}

def deg (g : E → V × V) (G : List E) (c : E → Int) (v : V) :=
  (G.map fun e => if (g e).1=v ∨ (g e).2=v then c e else 0).sum

def pointOK (g : E → V × V) (G : List E) (k : Nat) (a : V × V) (c : E → Int)
    (f : Int) (D : Nat) :=
  (∀ e ∈ G, 0≤c e ∧ c e≤(D:Int)) ∧ (∀ v, deg g G c v≤f) ∧
    ∀ p, Connects g G k a p → Simple g a p → D ≤ mass p (fun e => (c e).toNat)

def oracle (g : E → V × V) (G : List E) (vs : List V) (k : Nat) (a : V × V)
    (c : E → Int) (f : Int) (D : Nat) : Option (E ⊕ V ⊕ List E) :=
  match G.find? (fun e => decide (¬(0≤c e ∧ c e≤(D:Int)))) with
  | some e => some (.inl e)
  | none =>
    match vs.find? (fun v => decide (¬deg g G c v≤f)) with
    | some v => some (.inr (.inl v))
    | none => (violates g G k a (fun e => (c e).toNat) D).map fun p => .inr (.inr p)

def answers (g : E → V × V) (G : List E) (k : Nat) (a : V × V) (c : E → Int)
    (f : Int) (D : Nat) : Option (E ⊕ V ⊕ List E) → Prop
  | none => pointOK g G k a c f D
  | some (.inl e) => e ∈ G ∧ ¬ (0≤c e ∧ c e≤(D:Int))
  | some (.inr (.inl v)) => ¬deg g G c v≤f
  | some (.inr (.inr p)) => (∀ e ∈ G, 0≤c e ∧ c e≤(D:Int)) ∧ bad g G k a (fun e => (c e).toNat) D p

theorem separation (all : ∀ v, v ∈ vs) :
    answers g G k a c f D (oracle g G vs k a c f D) := by
  unfold oracle
  split
  next e h =>
    have m := List.find?_some h
    exact ⟨List.mem_of_find?_eq_some h,of_decide_eq_true m⟩
  next h =>
    have cn : ∀ e ∈ G, 0≤c e ∧ c e≤(D:Int) := by simpa [List.find?_eq_none] using h
    split
    next v hv =>
      have m := List.find?_some hv
      change ¬deg g G c v≤f
      exact of_decide_eq_true m
    next hv =>
      have dc : ∀ v ∈ vs, deg g G c v≤f := by simpa [List.find?_eq_none] using hv
      cases hp : violates g G k a (fun e => (c e).toNat) D with
      | some p => exact ⟨cn,valid hp⟩
      | none =>
        refine ⟨cn,fun v => dc v (all v),?_⟩
        intro p t s
        apply Nat.le_of_not_gt
        intro lt
        obtain ⟨q,hq⟩ := detect (show bad g G k a (fun e => (c e).toNat) D p from ⟨t,s,lt⟩)
        rw [hp] at hq
        contradiction

theorem iff_ok (all : ∀ v, v ∈ vs) :
    oracle g G vs k a c f D = none ↔ pointOK g G k a c f D := by
  have h := separation (g:=g) (G:=G) (k:=k) (a:=a) (c:=c) (f:=f) (D:=D) all
  constructor
  · intro eq
    rw [eq] at h
    exact h
  intro ok
  cases b : oracle g G vs k a c f D with
  | none => rfl
  | some z =>
    rw [b] at h
    exfalso
    rcases z with e|v|p
    · exact h.2 (ok.1 e h.1)
    · exact h (ok.2.1 v)
    · exact Nat.not_lt_of_ge (ok.2.2 p h.2.1 h.2.2.1) h.2.2.2
end Separate55
