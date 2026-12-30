import FiniteTwo
set_option autoImplicit false
namespace Bridge.Clean.Budget
open Wing.Option FiniteScope
open scoped Classical
variable {P V X Y : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
    {ps : List P} {vs : List V} {n p T k a b : Nat} {o : Bool}
open Sampling
variable {l : List X} {j : Nat}

noncomputable def duo (l : List X) := table l (fun a => l.erase a)
noncomputable def trio (l : List X) := table l (fun a => duo (l.erase a))

theorem duoND (nd : l.Nodup) : (duo l).Nodup :=
  tableND nd (fun _ _ => List.erase_sublist.nodup nd)

theorem trioND (nd : l.Nodup) : (trio l).Nodup :=
  tableND nd (fun _ _ => duoND (List.erase_sublist.nodup nd))

theorem twoMem (nd : l.Nodup) {x y : X} (m : (x,y)∈duo l) : x∈l ∧ y∈l ∧ x≠y := by
  obtain ⟨a,b⟩ := member.mp m
  obtain ⟨e,k⟩ := nd.mem_erase_iff.mp b
  exact ⟨a,k,Ne.symm e⟩

theorem threeMem (nd : l.Nodup) {x y z : X} (m : (x,y,z)∈trio l) :
    x∈l ∧ y∈l ∧ z∈l ∧ x≠y ∧ x≠z ∧ y≠z := by
  obtain ⟨a,b⟩ := member.mp m
  obtain ⟨i,j,h⟩ := twoMem (List.erase_sublist.nodup nd) b
  obtain ⟨e,k⟩ := nd.mem_erase_iff.mp i
  obtain ⟨f,g⟩ := nd.mem_erase_iff.mp j
  exact ⟨a,k,g,Ne.symm e,Ne.symm f,h⟩

theorem twoMin (t : j+1≤l.length) : j^2≤(duo l).length := by
  rw [Nat.pow_two]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega : j≤l.length))
    (tableMin (fun a h => by rw [List.length_erase_of_mem h];omega))

theorem threeMin (t : j+2≤l.length) : j^3≤(trio l).length := by
  rw [Nat.pow_succ,Nat.mul_comm]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (by omega : j≤l.length))
  exact tableMin (fun a h => twoMin (by rw [List.length_erase_of_mem h];omega))

theorem single (h : Excludes E All 2) {r u : P} {x y : V} (a : E r x y) (b : E u x y) : r=u := by
  apply Classical.byContradiction
  intro ne
  apply h (r:=u) (v:=fun i => if i=0 then x else y) (e:=fun _ => r) (m:=1) (by decide)
  exact ⟨by decide,b,fun i j => by rw [show i=0 by omega];exact a,fun _ _ => trivial,fun _ _ => ne⟩

theorem three (D : Data E s ps vs) (h : Excludes E All 2) {r u t : P} {x y : V}
    (a : r≠u) (b : r≠t) (c : u≠t)
    (i : inc s r x) (j : inc s u x) (k : inc s t x)
    (i' : inc s r y) (j' : inc s u y) (k' : inc s t y) : x=y := by
  apply Classical.byContradiction
  intro ne
  rcases D.sys.total i i' ne with f|f <;> rcases D.sys.total j j' ne with g|g <;>
    rcases D.sys.total k k' ne with v|v <;>
    first | exact a (single h f g) | exact b (single h f v) | exact c (single h g v)
end Bridge.Clean.Budget
