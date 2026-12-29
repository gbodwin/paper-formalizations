prelude
import Attempt52
namespace Repair52
open JointCover Coordinate Event38 Select49 Prose51 Duo47 Branch38 ClusterLaw Corrected
variable {u x N t D W f q β : Nat}
  {G K input : List (LocalGraph.E N)} {J : Type}
  {js : List J} {ts : J → List (Fin N)}

def missing (G : List (LocalGraph.E N)) (I : List J) (ts : J → List (Fin N)) :=
  G.find? fun e => !(I.any fun i => decide (e.1 ∈ ts i ∧ e.2 ∈ ts i))

theorem good (ok : missing G js ts = none) :
    ∀ e ∈ G, ∃ i ∈ js, e.1 ∈ ts i ∧ e.2 ∈ ts i := by
  simpa [missing,List.find?_eq_none] using ok

theorem cut (z : Scale N t (threshold N 1 D) u x) (pd : 0<D) (pw : 0<W)
    (ng : G.Nodup) (loop : ∀ e ∈ G, e.1≠e.2)
    (pad : Padded G js ts q) (pq : 0<q) (hq : q≤limit N u x)
    {e : LocalGraph.E N} (hit : missing G (chosen js ts W 1) ts = some e) :
    Pay id G (star G e.1) (LocalGraph.vs N) (D*u) (20*u) (x+1) (limit N u x*W) := by
  have pu : 0<u := by have := z.two;omega
  have edge := List.mem_of_find?_eq_some hit
  have no := List.find?_some hit
  obtain ⟨i,m,a,o⟩ := pad.ball e.1
  have small : (ts i).length<W := by
    apply Nat.lt_of_not_ge
    intro le
    have mem : i ∈ chosen js ts W 1 :=
      List.mem_filter.mpr ⟨m,decide_eq_true (by rw [one pw];exact le)⟩
    simp at no
    exact no i mem a (o e.2 (.inl edge))
  exact trim LocalGraph.mem (Nat.succ_pos x) (by omega : 0<20*u)
    (by rw [LocalGraph.size];exact Nat.le_of_lt z.high)
    (Nat.mul_pos pd pu) pw (Nat.lt_of_lt_of_le pq hq) ng edge (loop _ edge) small o

theorem sure {X : Type} {P : X → Prop} {y : X} {a d : Nat} (h : P y) :
    risk [y] P a d := by
  simp [risk,Sample.count,h]

theorem weaken {X : Type} {P : X → Prop} {ys : List X} {a b d : Nat} (r : risk ys P a d)
    (le : a ≤ b) : risk ys P b d :=
  ⟨r.1,Nat.le_trans r.2 (Nat.mul_le_mul_left _ le)⟩
end Repair52
