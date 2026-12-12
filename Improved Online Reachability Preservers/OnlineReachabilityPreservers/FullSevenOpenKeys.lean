import OnlineReachabilityPreservers.FullSevenOpenSides
import OnlineReachabilityPreservers.FullSevenChoiceBound

/-! Coordinate the two choices by the directed cycle of row indices.
A fixed label can occupy only one source position in that cycle. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.OpenTurn
open Finset
open scoped Classical
variable {I V : Type*} [LinearOrder I]
    (rows : I → List V) (F : I × V → I × I)

def cycleKey (T P Q : I) : Finset (I × I) := {(T,P),(P,Q),(Q,T)}

theorem rotate_key (T P Q : I) : cycleKey Q T P = cycleKey T P Q := by
  ext e
  simp only [cycleKey,mem_insert,mem_singleton]
  tauto

noncomputable def color (T P Q : I) : Bool :=
  if Forced rows F P Q T ∧ Forced rows F Q T P then decide (T < P)
  else decide (Forced rows F P Q T)

theorem colors {T P Q : I} (tp : T ≠ P)
    (a : Forced rows F T P Q ∨ Forced rows F Q T P)
    (b : Forced rows F Q T P ∨ Forced rows F P Q T)
    (d : Forced rows F P Q T ∨ Forced rows F T P Q) (bit : Bool) :
    (Forced rows F T P Q ∧ bit = color rows F T P Q) ∨
    (Forced rows F Q T P ∧ bit = color rows F Q T P) ∨
    (Forced rows F P Q T ∧ bit = color rows F P Q T) := by
  by_cases t : Forced rows F T P Q
  · by_cases q : Forced rows F Q T P
    · by_cases p : Forced rows F P Q T
      · simp only [color,t,p,q,and_self,ite_true,true_and]
        cases bit <;> simp <;> grind
      cases bit <;> simp [color,t,q,p]
    have p := b.resolve_left q
    cases bit <;> simp [color,t,q,p]
  have q := a.resolve_left t
  have p := d.resolve_right t
  cases bit <;> simp [color,t,q,p]

def Eligible (t : I × V) : Prop :=
  t.1 ≠ (F t).1 ∧ Corner rows t.1 (F t).1 (F t).2 t.2

noncomputable def key (t : I × V) : Finset (I × I) :=
  if Eligible rows F t then cycleKey t.1 (F t).1 (F t).2 else ∅

theorem at_label {t s : I × V} (h : Eligible rows F t)
    (eq : key rows F t = key rows F s) (label : s.2 = t.2) : t = s := by
  have e : (t.1,(F t).1) ∈ key rows F s := by
    rw [← eq]
    simp [key,h,cycleKey]
  by_cases g : Eligible rows F s
  · simp only [key,g,ite_true,cycleKey,mem_insert,mem_singleton,Prod.mk.injEq] at e
    rcases e with a|a|a
    · exact Prod.ext a.1 label.symm
    · exact (g.2.2.2 (by rw [label,← a.2]; exact h.2.2.1)).elim
    exact (g.2.2.2 (by rw [label,← a.1]; exact h.2.1)).elim
  simp [key,g] at e

variable [Fintype I] [Fintype V]

noncomputable def scheme : Choices (I × V) (Finset (I × I)) where
  active := univ.filter (Eligible rows F)
  key := key rows F
  side := fun t => color rows F t.1 (F t).1 (F t).2
  dest := fun t => ((F t).1,t.2)
  apart := by
    intro t ht eq
    have h := (mem_filter.mp ht).2
    exact h.1 (congrArg Prod.fst (at_label rows F h eq rfl))
  second := by
    intro t ht _ ne eq
    exact ne (at_label rows F (mem_filter.mp ht).2 eq rfl).symm

end OnlineReachabilityPreservers.OpenTurn
