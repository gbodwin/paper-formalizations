prelude
import Repair52
namespace Repair52
open JointCover Host Fabric
variable {V E A : Type} [DecidableEq E] [DecidableEq V] [DecidableEq A]
  {phys : E → V × V} {g : A → V × V} {G S input K : List E} {vs : List V}
  {h k m W : Nat} {D : List A}

structure Pass (A E : Type) where
  done : List A
  rest : List A
  path : A → List E

def perform (sweep : List A → Pass A E) : Nat → List A → Sum (List E) (A → List E)
  | 0, _ => .inr (fun _ => [])
  | t+1, xs =>
    let a := sweep xs
    if a.done.length < a.rest.length then .inl (a.done.flatMap a.path)
    else match perform sweep t a.rest with
      | .inl cut => .inl cut
      | .inr p => .inr (fun x => if x ∈ a.done then a.path x else p x)

omit [DecidableEq V] in
theorem combine {U R : List A} {b p : A → List E} {L C : Nat}
    (hn : D.Nodup) (hp : (U++R).Perm D)
    (hu : Embeds g phys U G L L b) (hr : Embeds g phys R G L C p) :
    Embeds g phys D G L (L+C) (fun a => if a ∈ U then b a else p a) := by
  let f := fun a => if a ∈ U then b a else p a
  have hd := (List.nodup_append.mp (hp.nodup_iff.mpr hn)).2.2
  have e1 : ∀ a ∈ U, f a = b a := fun a ha => by simp [f,ha]
  have e2 : ∀ a ∈ R, f a = p a := by
    intro a ha
    have h : a ∉ U := fun h' => hd a h' a ha rfl
    simp [f,h]
  change Embeds _ _ _ _ _ _ f
  constructor
  · intro a ha
    rcases List.mem_append.mp (hp.mem_iff.mpr ha) with h|h
    · rw [e1 a h];exact hu.1 a h
    · rw [e2 a h];exact hr.1 a h
  · intro e
    rw [mjoin,← permMass hp,appMass]
    apply Nat.add_le_add
    · have h := hu.2 e
      rw [mjoin] at h
      exact Nat.le_trans (Nat.le_of_eq (list_congr (fun a ha => by rw [e1 a ha]))) h
    · have h := hr.2 e
      rw [mjoin] at h
      exact Nat.le_trans (Nat.le_of_eq (list_congr (fun a ha => by rw [e2 a ha]))) h

def branch {X Y : Type} (z : Sum X Y) (f : X → Prop) (g : Y → Prop) :=
  match z with
  | .inl x => f x
  | .inr y => g y

theorem route (sweep : List A → Pass A E)
    (ok : ∀ xs : List A, xs.Nodup → let a := sweep xs
      Round phys G g xs a.done a.rest a.path (span h k))
    (hv : ∀ v, v ∈ vs) (hm : 0<m) (hk : 0<k) (sz : vs.length≤m^k)
    (nd : D.Nodup) (hd : ∀ a ∈ D, (g a).1 ≠ (g a).2) (hl : ∀ v, load g D v ≤ W)
    (near : ∀ a ∈ D, AtMost phys G h (g a)) (t : Nat) (ht : D.length<2^t) :
    branch (perform sweep t D) (fun S => Pay phys G S vs h k m W)
      (Embeds g phys D G (span h k) (t*span h k)) := by
  induction t generalizing D with
  | zero =>
    have e : D=[] := List.length_eq_zero_iff.mp (by rw [Nat.pow_zero] at ht;omega)
    subst D
    exact ⟨by simp,fun _ => Nat.zero_le _⟩
  | succ t ih =>
    let a := sweep D
    have r := ok D nd
    rw [perform]
    split
    next bad => exact failed hv hm hk sz hd hl near r bad
    next good =>
      have sub : a.rest ⊆ D := fun _ ha => r.1.mem_iff.mp (List.mem_append.mpr (.inr ha))
      have cap (v) : load g a.rest v≤W := by
        have e := hl v
        unfold load at e
        rw [←permMass r.1,appMass] at e
        exact Nat.le_trans (Nat.le_add_left _ _) e
      have small : a.rest.length < 2^t := by
        rw [Nat.pow_succ,←r.1.length_eq,List.length_append,Nat.mul_two] at ht
        unfold a;omega
      have y := ih (List.nodup_append.mp (r.1.nodup_iff.mpr nd)).2.1
        (fun z hz => hd z (sub hz)) cap (fun z hz => near z (sub hz)) small
      unfold a at y
      cases b : perform sweep t (sweep D).rest with
      | inl cut => rw [b] at y;exact y
      | inr p =>
        rw [b] at y
        rw [Nat.succ_mul,Nat.add_comm]
        exact combine nd r.1 r.2.1 y
end Repair52
