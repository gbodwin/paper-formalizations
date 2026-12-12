import OnlineReachabilityPreservers.GroveOrder

/-! On a short cycle, every step admits a short return on other rows. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Grove
open Equiv
local notation "Before" => SourceAudit.BeforeIn
variable {V I : Type*} [LinearOrder V] {rows kept : I → List V} {h : ℕ}

def Back (rows : I → List V) (h : ℕ) (i : I) (x y : V) : Prop :=
  Before rows i x y ∧ ∃ a, Route rows y x a ∧ a.Nodup ∧ i ∉ a ∧ a.length ≤ h

def UniqueStart (rows : I → List V) (h : ℕ) : Prop :=
  ∀ i x y z, Back rows h i x z → Back rows h i y z → x = y

private theorem rotate {a b : List I} {x y : V} (f : Perm V)
    (up : ∀ i x y, Back kept h i x y → f x < f y)
    (r : Route kept x y a) (s : Route kept y x b)
    (nd : (a ++ b).Nodup) (short : a.length + b.length ≤ h+1) : f x ≤ f y := by
  induction r generalizing b with
  | nil => exact le_rfl
  | @cons i x v y a step tail ih =>
    have whole : (i :: (a ++ b)).Nodup := nd
    obtain ⟨off,simple⟩ := List.nodup_cons.mp whole
    rw [List.length_cons] at short
    have lt := up i x v ⟨step,a ++ b,tail.append s,simple,off,by rw [List.length_append]; omega⟩
    refine lt.le.trans (ih (s.append (.single step)) ?_ ?_)
    · rw [← List.append_assoc]
      exact List.nodup_append_comm.mp (show ([i] ++ (a ++ b)).Nodup from whole)
    rw [List.length_append,List.length_singleton]
    omega

theorem no_cycle (f : Perm V) (up : ∀ i x y, Back kept h i x y → f x < f y) :
    NoCycle kept h := by
  intro i x y a step back nd off len
  have lt := up i x y ⟨step,a,back,nd,off,len⟩
  have le := rotate f up back (.single step)
    (List.nodup_append_comm.mp (show ([i] ++ a).Nodup from List.nodup_cons.mpr ⟨off,nd⟩))
    (by simpa using len)
  exact lt.not_ge le

end OnlineReachabilityPreservers.Detour.Grove
