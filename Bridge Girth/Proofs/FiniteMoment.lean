import FiniteLedger
set_option autoImplicit false
namespace Bridge.Clean.Hop.Gap.Short
open Dye Core Time.Nest Time.Nest.Scale Time.Nest.Scale.Six
variable {P V X : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p H k b T h d : Nat}
  {q a t r : P} {x y z u v : V} {F : Levels s E A b h} {f : P → Nat} {l j : List P}
  {R : P → V → Prop}
open scoped Classical
variable {c w : Nat}

theorem average (D : Data E s ps vs) (o : Strict A)
    (free : Free E A k) (hk : 3≤k) (size : 4*d+1≤k) (room : vs.length < c^d)
    (F : Levels s E A b h) :
    count (meets s A) (openHit F) ≤ 4*(s.length*c+ps.length*ps.length) := by
  have m := mon (s:=meets s A) (fun i _ => point D o F i)
  rw [scale,flags,scale,← sSwap] at m
  have a := sMon 2 ps (F:=fun f => total (meets s A) (fun i => flag (bright F f i)))
    (G:=fun _ => s.length*c+ps.length*ps.length)
    (fun f => by rw [flags]; exact countAll D o free hk size room F f)
  rw [sConst] at a
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<2) (n:=ps.length))
  rw [Nat.mul_left_comm _ 4]
  exact Nat.le_trans m (Nat.mul_le_mul_left _ a)

theorem tally (D : Data E s ps vs) (o : Strict A)
    (free : Free E A k) (hk : 3≤k) (size : 4*d+1≤k) (room : vs.length < c^d)
    (F : Levels s E A 2 h) :
    (meets s A).length ≤ 4*(s.length*c)+s.length+8*(ps.length*ps.length) := by
  have L := Time.law D o free (by omega)
  have a := Nat.le_trans (mono (sub (s:=meets s A) (P:=middle F)))
    (average D o free hk size room F)
  have m := Nat.add_le_add a (closed D L F)
  rw [part] at m
  have n := Nat.add_le_add m (Time.Nest.cost F L D)
  change count (meets s A) (middle F) + _ ≤ _ at n
  rw [part] at n
  omega

theorem second (sys : Feasible true n p k T) (hk : 3≤k) (size : 4*d+1≤k)
    (room : n < c^d) : T*T ≤ n*((8*c+3)*T+16*(p*p)) := by
  obtain ⟨_,_,_,_,_,_,_,o,D,g,rfl,rfl,rfl⟩ := sys
  obtain ⟨F⟩ := divide (A:=_) D (by omega : 0<Nat.log2 _+1) (by decide : 0<2)
    (Nat.le_of_lt Nat.lt_log2_self)
  have a := tally D o g hk size room F
  have b := bothWays D.nd o
  apply Nat.le_trans (sumCol D.nd D.vertices D.col)
  apply Nat.mul_le_mul_left
  rw [Nat.add_mul,Nat.mul_assoc 8,Nat.mul_comm c]
  omega

theorem finiteUpper (sys : Feasible true n p k T) (hk : 3≤k) (size : 4*d+1≤k)
    (room : n < c^d) (cover : n*(p*p)≤w*w) : T ≤ (8*c+3)*n+4*w := by
  apply Time.Nest.root
  apply Nat.le_trans (second sys hk size room)
  calc
    _ = (8*c+3)*n*T + 16*(n*(p*p)) := by rw [Nat.mul_add]; ac_rfl
    _ ≤ (8*c+3)*n*T + 16*(w*w) := Nat.add_le_add_left (Nat.mul_le_mul_left _ cover) _
    _ = _ := by rw [show 16=4*4 by rfl]; ac_rfl

theorem logarithmic (sys : Feasible true n p k T) (hk : 5≤k)
    (room : n < 2^(k+1)) (cover : n*(p*p)≤w*w) : T ≤ 4099*n+4*w := by
  let d := (k-1)/4
  have pow : n < 512^d := by
    rw [show 512=2^9 by decide,←Nat.pow_mul]
    exact Nat.lt_of_lt_of_le room (Nat.pow_le_pow_right (by decide) (by unfold d;omega))
  exact finiteUpper sys (by omega) (by unfold d;omega) pow cover

end Bridge.Clean.Hop.Gap.Short
