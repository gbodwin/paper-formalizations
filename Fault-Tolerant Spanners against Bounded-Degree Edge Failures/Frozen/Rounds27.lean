prelude
import Greedy27
namespace Coordinate
open JointCover Fabric Moving
variable {A V : Type} [DecidableEq V] {g : A → V × V} {D : List A} {G : List (V × V)}
  {W q B H h s C i : Nat}

theorem half {x u n M B q H : Nat} (h : 0<H)
    (z : x*H ≤ q*(M*B)) (a : M*(q*B*H) ≤ u*H)
    (c : u+x*H ≤ n*H) : x+x≤n := by
  have p : x*H ≤ u := by
    apply Nat.le_of_mul_le_mul_right _ h
    apply Nat.le_trans (Nat.mul_le_mul_right _ z)
    rw [show q*(M*B)*H=M*(q*B*H) by rw [Nat.mul_left_comm q M,Nat.mul_assoc M]]
    exact a
  apply Nat.le_of_mul_le_mul_right _ h
  rw [Nat.add_mul]
  omega

theorem merge {X : List A} {p u : A → List (V × V)} {L : Nat}
    (d : D.Nodup)
    (w : ∀ a ∈ D, a ∉ X → Connects id G H (g a) (p a))
    (c : ∀ e, mass (D.flatMap p) (hit e) ≤ C)
    (k : Embeds g id X G H L u) : ∃ r, Embeds g id D G H (C+L) r := by
  classical
  let r := fun a => if a ∈ X then u a else p a
  refine ⟨r,?_,?_⟩
  · intro a m
    unfold r
    split
    next h => exact k.1 a h
    next h => exact w a m h
  · intro e
    let cost := fun a => if a ∈ X then mass (u a) (hit e) else 0
    have b := subsetCost (X:=X) d cost (fun a _ h => by simp [cost,h])
    have l : mass X cost ≤ L := by
      have z := k.2 e
      rw [mjoin] at z
      apply Nat.le_trans _ z
      exact mono (fun a m => by simp [cost,m])
    apply Nat.le_trans _ (Nat.add_le_add (c e) (Nat.le_trans b l))
    rw [mjoin,mjoin,←mplus]
    apply mono
    intro a _
    by_cases t : a ∈ X <;> simp [cost,r,t]

theorem direct (nd : G.Nodup) (ex : Expands G W h s B)
    (hw : 0<W) (hp : 0<s*h)
    (d : D.Nodup) (t : ∀ a ∈ D, AtMost id G h (g a))
    (l : Directed g D (q*W)) (short : D.length < 2^i) :
    ∃ p, Embeds g id D G (s*h) (i*(q*B*(s*h)+s*h)) p := by
  classical
  induction i generalizing D with
  | zero =>
    have n : D=[] := List.eq_nil_of_length_eq_zero (by rw [Nat.pow_zero] at short;omega)
    subst D;exact ⟨fun _ => [],by simp [Embeds]⟩
  | succ i ih =>
    obtain ⟨X,sub,p,u,c,k,z⟩ := pass g G d (q*B*(s*h)) (s*h)
    have tx : ∀ a ∈ X, AtMost id G h (g a) := fun a m => t a (sub.subset m)
    have dx := sub.nodup d
    have lx : Directed g X (q*W) := by
      intro r v
      apply Nat.le_trans _ (l r v)
      have h := charge (used:=X) (links:=D) (fun _ h => sub.subset h)
        (oneHit dx) (fun a => hit v (port g r a))
      rwa [Nat.mul_one] at h
    have b := blocked ex hw hp tx lx barrierCut
      (fun a m good => z a m (passage good))
    have a := half hp b (price nd) k
    rw [Nat.pow_succ] at short
    obtain ⟨p',ok⟩ := ih dx tx lx (by omega)
    rw [Nat.succ_mul,Nat.add_comm]
    exact merge d u c ok

theorem derived {vs : List V}
    (hv : ∀ x, x ∈ vs) (nd : G.Nodup) (ex : Expands G W h s B)
    (hw : 0<W) (hp : 0<s*h) (bound : vs.length*(q*W)<2^i) :
    HostRouter id g G h (q*W) (s*h) (i*(q*B*(s*h)+s*h)) := by
  intro D d t l
  exact direct nd ex hw hp d t (ports l) (Nat.lt_of_le_of_lt (supply_bound hv l) bound)
end Coordinate
