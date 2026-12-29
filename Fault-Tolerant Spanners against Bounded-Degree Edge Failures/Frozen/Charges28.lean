prelude
import Layers28
namespace Corridor
open JointCover Fabric Moving
variable {b L H W B : Nat}
variable {x y z : V b L} {D G : List (E b L)} {w : E b L → Nat}

def stars (x : V b L) (e : E b L) := hit x e.1 + hit x e.2
def toll (G : List (E b L)) (w : E b L → Nat) (x : V b L) :=
  mass G (fun e => stars x e*w e)

theorem slice {k : Fin 14} (cov : Covers graph G) (wc : Cut graph H w)
    (cl : ∀ i : Fin b, close x (node k i)) :
    mass (List.finRange b) (fun i => w (x,node k i)) ≤ toll G w x := by
  let Z := (List.finRange b).map (@node b L k)
  let a := fun (v : V b L) (e : E b L) => physical e (x,v)*w e
  rw [show mass (List.finRange b) (fun i => w (x,node k i)) =
    mass Z (fun v => w (x,v)) from (mapMass _ (node k) (fun v => w (x,v))).symm]
  apply Nat.le_trans (m:=mass Z (fun v => mass G (a v)))
  · apply mono
    intro v h
    by_cases e : x=v
    · rw [e,wc.zero];omega
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    rcases cov _ _ ⟨cl i,e⟩ with m|m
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
  have n : Z.Nodup := mapped (by simp [node])
  have f (u v : V b L) : mass Z (fun z => hit (u,v) (x,z)) ≤ hit x u := by
    by_cases h : x=u
    · subst u;have zz := oneHit n v;unfold hit at zz;simpa [hit] using zz
    · simp [hit,h,Ne.symm h,mconst]
  rcases e with ⟨u,v⟩
  unfold physical stars
  rw [mplus]
  exact Nat.add_le_add (f u v) (f v u)

theorem tollBound (k : Fin 14) :
    mass (List.finRange b) (fun i => toll G w (node k i)) ≤ mass G w*2 := by
  let Z := (List.finRange b).map (@node b L k)
  have n : Z.Nodup := mapped (by simp [node])
  rw [←mapMass (List.finRange b) (node k) (toll G w)]
  unfold toll;rw [swapMass,←mscale]
  apply mono
  intro e _
  rw [mscale,Nat.mul_comm]
  apply Nat.mul_le_mul_left
  unfold stars;rw [mplus]
  have a (v : V b L) : mass Z (fun z => hit z v) ≤ 1 := by
    have t := oneHit n v;unfold hit at t ⊢;simpa only [eq_comm] using t
  exact Nat.add_le_add (a _) (a _)

theorem cheap (p : 0<b) (G : List (E b L)) (w : E b L → Nat) (k : Fin 14) :
    ∃ z, pos z=k ∧ toll G w z ≤ mass G w*2/b := by
  have z := tollBound (G:=G) (w:=w) k
  have t : mass G w*2 < (List.finRange b).length*(mass G w*2/b+1) := by
    rw [List.length_finRange,Nat.mul_comm b]
    exact (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self _)
  obtain ⟨i,_,a⟩ := small_choice (Nat.lt_of_le_of_lt z t)
  exact ⟨node k i,rfl,Nat.le_of_lt_succ a⟩

theorem endpointBound (u : WeightedUnit (fun _ => W) D) (r : Bool) :
    mass D (fun a => toll G w (if r then a.2 else a.1)) ≤ mass G w*(W+W) := by
  unfold toll;rw [swapMass,←mscale]
  apply mono
  intro e _
  rw [mscale,Nat.mul_comm]
  apply Nat.mul_le_mul_left
  unfold stars;rw [mplus]
  have p (v : V b L) : mass D (fun a => hit (if r then a.2 else a.1) v) ≤ W := by
    have t := u r v
    unfold loadSide hit at t;unfold hit;simpa only [eq_comm] using t
  exact Nat.add_le_add (p _) (p _)
end Corridor
