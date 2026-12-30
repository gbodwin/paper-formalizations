import ProductHop
set_option autoImplicit false
namespace Bridge.Clean.Hop
open Dye
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p k T m L H i j c : Nat} {r q a : P} {x y z : V}

variable {d w : Nat} {f : V → Nat}

theorem supportMean {F G : (V → Nat) → Nat}
    (le : ∀ g, (∀ x ∈ vs, g x < d) → F g ≤ G g) :
    sumD d vs F ≤ sumD d vs G := by
  induction vs generalizing F G with
  | nil => exact le _ (by simp)
  | cons x l ih =>
    apply ih
    intro g h
    apply mon
    intro i mi
    apply le
    intro y my
    by_cases e : y=x
    · subst y; rw [same]; exact List.mem_range.mp mi
    rw [away _ _ e]
    exact h _ ((List.mem_cons.mp my).resolve_left e)

theorem sumAdd (d : Nat) (vs : List V) (F G : (V → Nat) → Nat) :
    sumD d vs (fun f => F f + G f) = sumD d vs F + sumD d vs G := by
  induction vs generalizing F G with
  | nil => rfl
  | cons _ _ ih => simp only [sumD,add,ih]

theorem collide (mx : x ∈ vs) (my : y ∈ vs) (ne : x≠y) (d : Nat) :
    d * sumD d vs (fun f => flag (f x = f y)) = d^vs.length := by
  have re : ∀ f : V → Nat, (∀ u ∈ vs, f u < d) →
      total (List.range d) (fun i => flag (f x=i)*flag (f y=i)) = flag (f x=f y) := by
    intro f h
    have a := onlyOne (List.mem_range.mpr (h x mx)) List.nodup_range (fun i => flag (f y=i))
    simpa only [eq_comm (a := f x)] using a
  let F := fun (f : V → Nat) i => flag (f x=i)*flag (f y=i)
  have e : sumD d vs (fun f => flag (f x=f y)) =
      sumD d vs (fun f => total (List.range d) (F f)) :=
    Nat.le_antisymm (supportMean (fun g h => Nat.le_of_eq (re g h).symm))
      (supportMean (fun g h => Nat.le_of_eq (re g h)))
  rw [e,sSwap,← scale]
  have t : total (List.range d) (fun i => d * sumD d vs (fun f => F f i)) =
      total (List.range d) (fun i => sumD d vs (fun f => flag (f y=i))) := by
    apply Dye.eq
    intro i hi
    simpa only [F,away _ _ (Ne.symm ne)] using
      (condition mx hi (fun f => flag (f y=i))).symm
  rw [t,← sSwap d vs (List.range d) (fun f i => flag (f y=i))]
  have a : ∀ f : V → Nat, (∀ u ∈ vs, f u < d) →
      total (List.range d) (fun i => flag (f y=i)) = 1 := by
    intro f h
    simpa only [Nat.mul_one,eq_comm (a := f y)] using
      onlyOne (List.mem_range.mpr (h y my)) List.nodup_range (fun _ => 1)
  rw [← Nat.mul_one (d^vs.length),← sConst]
  exact Nat.le_antisymm (supportMean (fun g h => Nat.le_of_eq (a g h)))
    (supportMean (fun g h => Nat.le_of_eq (a g h).symm))

def key (f : V → Nat) (z : P × V) := (z.1,f z.2)

theorem energy (D : Data E s ps vs) (cap : ∀ z ∈ s, mass s Prod.fst z.1 ≤ w*d)
    (z : P × V) (mz : z ∈ s) :
    d * sumD d vs (fun f => mass s (key f) (key f z)) ≤ d^vs.length*(w+1)*d := by
  let F := fun f u => flag (key f u = key f z)
  have e : (fun f => mass s (key f) (key f z)) = fun f => total s (F f) :=
    funext (fun _ => (flags _ _).symm)
  rw [e,sSwap,← scale]
  let N := d^vs.length
  have a : total s (fun u => d * sumD d vs (fun f => F f u)) ≤
      total s (fun u => N*flag (u.1=z.1) + flag (u=z)*(d*N)) := by
    apply mon; intro u mu
    by_cases r : u.1=z.1
    · by_cases b : u=z
      · subst u; simp [F,flag,sConst,N]
      have ne : u.2≠z.2 := fun a => b (Prod.ext r a)
      have c := collide (D.col u mu) (D.col z mz) ne d
      simpa [F,key,r,b,N,show flag True=1 by simp [flag],show flag False=0 by simp [flag]] using Nat.le_of_eq c
    simp [F,key,flag,r,sConst]
  rw [add,scale s N,flags,onlyOne mz D.nd (fun _ => d*N)] at a
  apply Nat.le_trans a
  have h := Nat.mul_le_mul_left N (cap _ mz)
  change N * mass s Prod.fst z.1 + d*N ≤ N*(w+1)*d
  rw [Nat.mul_succ,Nat.add_mul,Nat.mul_comm d N]
  rw [← Nat.mul_assoc] at h
  omega

end Bridge.Clean.Hop
