import Suborder
set_option autoImplicit false
namespace Bridge.Clean.Hop
open Dye
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p k T m L H i j c : Nat} {r q a : P} {x y z : V}

theorem product (D : Data E s ps vs) (o : Strict A) (free : ∀ k, Free E A k)
    (eh : EH vs.length p H) :
    ∃ M N : P → Nat, total ps M ≤ (H+1)*(p+ps.length) ∧
      total ps N ≤ (H+1)*(p+ps.length) ∧
      ∀ r, mass s Prod.fst r ≤ M r*N r := by
  obtain ⟨f,inj⟩ := ranking vs
  let g := fun x => count vs (fun y => f x < f y)
  obtain ⟨M,mc,_,no⟩ := pack D o free eh f
  obtain ⟨N,nc,mx,_⟩ := pack D o free eh g
  refine ⟨M,N,mc,nc,?_⟩
  intro r
  let l := select s (fun z => z.1=r)
  let lev := stairLevel (ascending E f r) (M r)
  have ok : ∀ z ∈ l, inc s r z.2 ∧ z.1=r := by
    rintro ⟨q,x⟩ h
    obtain ⟨m,e⟩ := sel.mp h
    change q=r at e; subst q; exact ⟨m,rfl⟩
  rw [← List.length_range (n := M r)]
  apply capacity l (fun z => lev z.2)
  · intro z m; exact List.mem_range.mpr (stairSmall (no r _ (ok z m).1))
  intro i hi
  let t := select l (fun z => lev z.2=i)
  have mem : ∀ x ∈ t.map Prod.snd, inc s r x ∧ lev x=i := by
    intro x h
    obtain ⟨z,m,rfl⟩ := List.mem_map.mp h
    exact ⟨(ok z (sel.mp m).1).1,(sel.mp m).2⟩
  change t.length ≤ N r
  rw [← List.length_map (f := Prod.snd)]
  apply mx
  refine ⟨mapDistinct (sub.nodup (sub.nodup D.nd)) ?_,fun x m => (mem x m).1,?_⟩
  · intro x a y b eq
    exact Prod.ext ((ok x (sel.mp a).1).2.trans (ok y (sel.mp b).1).2.symm) eq
  intro x y hx hy ed
  have a := (mem x hx).2
  have b := (mem y hy).2
  have xv : x ∈ vs := D.col _ (mem x hx).1
  have yv : y ∈ vs := D.col _ (mem y hy).1
  have lt : f y < f x := by
    rcases Nat.lt_trichotomy (f x) (f y) with u|u|u
    · have z : lev x < lev y := stairStrict (R := ascending E f r)
        ⟨ed,u⟩ (show lev x < M r by rw [a]; exact List.mem_range.mp hi)
      omega
    · have := inj _ xv _ yv u; subst y; exact False.elim (D.sys.irr ed)
    exact u
  exact strict (fun _ _ h => Nat.lt_trans lt h) xv (Nat.lt_irrefl _) lt

theorem linearize {l a b w : Nat} (prod : l ≤ a*b) (cap : l ≤ w*w) :
    2*l ≤ w*(a+b) := by
  have h : 4*l ≤ (a+b)*(a+b) := by
    have sq : 2*(a*b) ≤ a*a+b*b := by
      rcases Nat.le_total a b with u|u
      · have t := Nat.mul_le_mul_right (b-a) u
        rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm b a] at t
        have := Nat.mul_le_mul u u
        have := Nat.mul_le_mul_left a u
        omega
      have t := Nat.mul_le_mul_right (a-b) u
      rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm b a] at t
      have := Nat.mul_le_mul u u
      have j := Nat.mul_le_mul_left b u
      rw [Nat.mul_comm b a] at j
      omega
    rw [Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm b a]
    omega
  by_cases lo : 2*w ≤ a+b
  · have t := Nat.mul_le_mul_left w lo
    rw [show w*(2*w)=2*(w*w) by ac_rfl] at t
    omega
  have t := Nat.mul_le_mul_right (a+b) (Nat.le_of_not_ge lo)
  rw [Nat.mul_assoc] at t; omega

theorem bounded (D : Data E s ps vs) (o : Strict A) (free : ∀ k, Free E A k)
    (eh : EH vs.length p H) (cap : ∀ r ∈ ps, mass s Prod.fst r ≤ L*L) :
    s.length ≤ L*((H+1)*(p+ps.length)) := by
  obtain ⟨M,N,a,b,c⟩ := product D o free eh
  have h := mon (s := ps) (fun r m => linearize (c r) (cap r m))
  rw [scale,Time.Nest.totalMass D.labels D.row,scale,add,Nat.mul_add] at h
  have := Nat.mul_le_mul_left L a
  have := Nat.mul_le_mul_left L b
  omega

end Bridge.Clean.Hop
