prelude
import Blocks49
namespace Blocks49
open JointCover Fabric Moving
variable {n m H W : Nat} {x y : Fin n} {D G : List (LocalGraph.E n)} {w : LocalGraph.E n → Nat}
def stars (x : Fin n) (e : LocalGraph.E n) := hit x e.1 + hit x e.2
def toll (G : List (LocalGraph.E n)) (w : LocalGraph.E n → Nat) (x : Fin n) :=
  mass G (fun e => stars x e*w e)

theorem slice {Z : List (Fin n)} (nZ : Z.Nodup)
    (cov : Covers (Coordinate.Adj (left n m)) G) (wc : Cut (Coordinate.Adj (left n m)) H w)
    (cl : ∀ v ∈ Z, color m v=color m x) :
    mass Z (fun v => w (x,v)) ≤ toll G w x := by
  let a := fun (v : Fin n) (e : LocalGraph.E n) => physical e (x,v)*w e
  apply Nat.le_trans (m:=mass Z (fun v => mass G (a v)))
  · apply mono
    intro v h
    by_cases e : x=v
    · rw [e,wc.zero];omega
    rcases cov x v (adj.mpr ⟨(cl v h).symm,e⟩) with m|m
    · apply Nat.le_trans _ (summand m _)
      apply Nat.le_mul_of_pos_left
      simp [physical,hit];omega
    · apply Nat.le_trans _ (summand m _)
      rw [wc.sym]
      apply Nat.le_mul_of_pos_left
      simp [physical,hit]
  rw [swapMass]
  apply mono
  intro e _
  unfold a;rw [mscale]
  apply Nat.mul_le_mul_right
  have f (u v : Fin n) : mass Z (fun z => hit (u,v) (x,z)) ≤ hit x u := by
    by_cases h : x=u
    · subst u;have zz := oneHit nZ v;unfold hit at zz;simpa [hit] using zz
    · simp [hit,h,Ne.symm h,mconst]
  rcases e with ⟨u,v⟩
  unfold physical stars
  rw [mplus]
  exact Nat.add_le_add (f u v) (f v u)

theorem endpointBound (u : WeightedUnit (fun _ => W) D) (r : Bool) :
    mass D (fun a => toll G w (if r then a.2 else a.1)) ≤ mass G w*(W+W) := by
  unfold toll;rw [swapMass,←mscale]
  apply mono
  intro e _
  rw [mscale,Nat.mul_comm]
  apply Nat.mul_le_mul_left
  unfold stars;rw [mplus]
  have p (v : Fin n) : mass D (fun a => hit (if r then a.2 else a.1) v) ≤ W := by
    have t := u r v
    unfold loadSide hit at t;unfold hit;simpa only [eq_comm] using t
  exact Nat.add_le_add (p _) (p _)
end Blocks49
