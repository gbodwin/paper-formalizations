import FlatColumn
set_option autoImplicit false
namespace Bridge.Clean.Time.Nest.Scale.Iter
open Dye
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {k b h : Nat} {q a t r c i j w : P}
  {x y z u v X Y : V} {F : Levels s E A b h}
variable {d : Nat}
variable {l : List P} {n m N B : Nat}

variable {L : Law E A s k} {D : Data E s ps vs} (p : Params L D F B m)
include p

theorem initial (x : V) (d : Nat) :
    d*(low F ps x 1).length ≤ d*(d+2*m)+extras F ps vs B m x := by
  obtain ⟨u,perm,a⟩ := orderedList L.ord (low F ps x 1) (sub.nodup (sub.nodup D.labels))
  rw [← perm.length_eq]
  by_cases big : d ≤ u.length
  · obtain ⟨Q,T,rfl,f,g⟩ := chop big
    have s := List.pairwise_append.mp a
    have nq := (List.nodup_append.mp (perm.nodup_iff.mpr (sub.nodup (sub.nodup D.labels)))).1
    have nt := (List.nodup_append.mp (perm.nodup_iff.mpr (sub.nodup (sub.nodup D.labels)))).2.1
    have fit := perm.subset
    have fq : Q ⊆ low F ps x 1 := fun _ z => fit (List.mem_append_left _ z)
    have ft : T ⊆ low F ps x 1 := fun _ z => fit (List.mem_append_right _ z)
    have sq : Q ⊆ ps := fun _ z => (lowInfo (fq z)).1
    have w : total Q (fun _ => T.length) ≤
        total Q (fun q => 2*m + total ps (fun t => flag (paid F ps vs B m x q t))) :=
      mon fun q z => pivot p (fq z) ft s.2.1 nt (s.2.2 q z)
    rw [Dye.const,add,Dye.const,f] at w
    have cost : total Q (fun q => total ps (fun t => flag (paid F ps vs B m x q t)))
        ≤ extras F ps vs B m x := sumSub nq sq _
    rw [g,Nat.mul_add,Nat.mul_add d d]
    omega
  exact Nat.le_trans (Nat.mul_le_mul_left d (by omega : u.length ≤ d+2*m))
    (Nat.le_add_right _ _)

theorem columnCost (x : V) (d : Nat) :
    d*(col s ps x).length ≤ d*(d+2*m)+extras F ps vs B m x+2*d*Nest.B F ps x := by
  have h := lost F ps x 1
  rw [Nat.one_mul,Nat.one_mul] at h
  have z := Nat.mul_le_mul_left d h
  rw [Nat.mul_add,show d*(2*Nest.B F ps x)=2*d*Nest.B F ps x by ac_rfl] at z
  exact Nat.le_trans z (Nat.add_le_add_right (initial p x d) _)

theorem main (d : Nat) :
    d*s.length ≤ d*(d+2*m)*vs.length+(B+4*d*b)*(ps.length*ps.length) := by
  have w := mon (s := vs) (f := fun x => d*(col s ps x).length)
    (g := fun x => d*(d+2*m)+extras F ps vs B m x+2*d*Nest.B F ps x)
    (fun x _ => columnCost p x d)
  rw [scale,allCols D,add,add,Dye.const,scale] at w
  apply Nat.le_trans w
  apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add_left (bill p) _)
    (Nat.mul_le_mul_left _ (overallB F D L)))
  apply Nat.le_of_eq
  rw [Nat.add_mul,← Nat.add_assoc,show 4=2*2 by rfl]
  ac_rfl

end Bridge.Clean.Time.Nest.Scale.Iter
