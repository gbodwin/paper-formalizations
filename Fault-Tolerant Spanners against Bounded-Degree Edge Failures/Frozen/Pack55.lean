prelude
import Pass55
namespace Pack55
open JointCover Fabric Moving Coordinate
variable {A V : Type} [DecidableEq V] [DecidableEq A] {g : A → V × V} {D : List A} {G : List (V × V)}
  {W q B H h s C i : Nat}

def route (g : A → V × V) (G : List (V × V)) (T H : Nat) :
    Nat → List A → A → List (V × V)
  | 0, _ => fun _ => []
  | j+1, D =>
    let (X,p) := pack g G T H D
    let u := route g G T H j X
    fun a => if a ∈ X then u a else p a

theorem join {X : List A} {p u : A → List (V × V)} {L : Nat}
    (d : D.Nodup)
    (w : ∀ a ∈ D, a ∉ X → Connects id G H (g a) (p a))
    (c : ∀ e, mass (D.flatMap p) (hit e) ≤ C)
    (k : Embeds g id X G H L u) : Embeds g id D G H (C+L) (fun a => if a ∈ X then u a else p a) := by
  let r := fun a => if a ∈ X then u a else p a
  change Embeds g id D G H (C+L) r
  refine ⟨?_,?_⟩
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

theorem valid (nd : G.Nodup) (ex : Expands G W h s B)
    (hw : 0<W) (hp : 0<s*h)
    (d : D.Nodup) (t : ∀ a ∈ D, AtMost id G h (g a))
    (l : Directed g D (q*W)) (short : D.length < 2^i) :
    Embeds g id D G (s*h) (i*(q*B*(s*h)+s*h)) (route g G (q*B*(s*h)) (s*h) i D) := by
  induction i generalizing D with
  | zero =>
    have n : D=[] := List.eq_nil_of_length_eq_zero (by rw [Nat.pow_zero] at short;omega)
    subst D;simp [Embeds]
  | succ i ih =>
    obtain ⟨X,p,eq,sub,u,c,k,z⟩ := checked g G d (q*B*(s*h)) (s*h)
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
    have ok := ih dx tx lx (by omega)
    rw [Nat.succ_mul,Nat.add_comm]
    simp only [route,eq]
    exact join d u c ok

end Pack55
