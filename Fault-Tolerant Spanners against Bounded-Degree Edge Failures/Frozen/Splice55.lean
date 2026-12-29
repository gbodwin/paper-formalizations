prelude
import Loop55
namespace Splice55
open JointCover Fabric
variable {V E X : Type} {g : E → V × V} {e : E} {p q : List E} {x y : V}

theorem perm {a b : List X} (m : a.Perm b) (w : X → Nat) : mass a w = mass b w := by
  induction m with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp;omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem replace (t : Trail g x y p) (m : e ∈ p) (a : Trail g (g e).1 (g e).2 q) :
    ∃ r, Trail g x y r ∧ (∀ w : E → Nat, mass r w + w e = mass p w + mass q w) := by
  induction t with
  | stay => contradiction
  | step u =>
    obtain rfl := List.mem_singleton.mp m
    exact ⟨_,a,fun w => by simp [Nat.add_comm]⟩
  | flip _ ih =>
    obtain ⟨r,u,h⟩ := ih m
    exact ⟨r,.flip u,h⟩
  | join t1 t2 ih1 ih2 =>
    rcases List.mem_append.mp m with m|m
    · obtain ⟨r,u,h⟩ := ih1 m
      refine ⟨_,.join u t2,fun w => ?_⟩
      rw [appMass,appMass];have := h w;omega
    · obtain ⟨r,u,h⟩ := ih2 m
      refine ⟨_,.join t1 u,fun w => ?_⟩
      rw [appMass,appMass];have := h w;omega

variable [DecidableEq E] {F : List E} {P : Plan E E} {d c : Nat}

def valid (g : E → V × V) (F : List E) (d c : Nat) (P : Plan E E) :=
  (∀ j ∈ P, Trail g (g j.1).1 (g j.1).2 j.2) ∧
  (∀ e ∈ F, d ≤ mass P (fun j => hit e j.1)) ∧ (∀ e, mass (used P) (hit e) ≤ c)

def effort (j : E × List E) : Nat := if j.2 = [j.1] then 0 else 1

def independent (F : List E) (P : Plan E E) :=
  ∀ j ∈ P, ∀ e ∈ F, e ∈ j.2 → j.1=e

theorem spare (cap : valid g F d c P) (lt : c<d) (m : e ∈ F) :
    ∃ q, (e,q) ∈ P ∧ q≠[e] := by
  apply Classical.byContradiction
  intro no
  have s := cap.2.2 e
  rw [used,mjoin] at s
  apply Nat.not_le_of_gt lt
  apply Nat.le_trans (cap.2.1 e m)
  apply Nat.le_trans _ s
  apply mono
  rintro ⟨u,l⟩ h
  by_cases eq : u=e
  · subst u
    have he : l=[e] := Classical.byContradiction (fun hn => no ⟨_,h,hn⟩)
    simp [he,hit]
  · simp [hit,eq]
end Splice55
