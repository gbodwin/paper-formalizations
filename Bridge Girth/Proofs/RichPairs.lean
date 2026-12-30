import ContactSlots
set_option autoImplicit false
namespace Bridge.Clean.Time.Nest.Scale
open Dye
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {k b h : Nat} {q a t r c i j w : P}
  {x y z u v X Y : V} {F : Levels s E A b h}
variable {d : Nat}

def exitAt (F : Levels s E A b h) (x : V) (q t r : P) :=
  good F x q t r ∧ ∃ c, good F x q t c ∧ A c r

def rich (F : Levels s E A b h) (ps : List P) (d : Nat) (x : V) (q t : P) :=
  joint s q t x ∧ d ≤ count ps (fun a => good F x q a t) ∧
    d ≤ count ps (exitAt F x q t)

noncomputable def H (F : Levels s E A b h) (ps : List P) (d : Nat) (x : V) :=
  pairs ps (fun q t => flag (rich F ps d x q t))

noncomputable def cost (F : Levels s E A b h) (ps : List P) (q t : P) (x y : V) :=
  pairs ps (fun a r => flag (Move F q a t r x y))

theorem oneWay (m : rich F ps d x q t) (n : rich F ps d y q t) (e : E q x y) :
    d*d ≤ cost F ps q t x y := by
  apply Nat.le_trans (Nat.mul_le_mul m.2.1 n.2.2)
  rw [← flags,← flags,← Trace.scaleR]
  apply mon
  intro a _
  rw [← scale]
  apply mon
  intro r _
  by_cases f : good F x q a t
  · by_cases g : exitAt F y q t r
    · have M : Move F q a t r x y := ⟨f,g.1,g.2,e⟩
      simp [flag,f,g,M]
    simp [flag,g]
  simp [flag,f]

theorem twoWays (L : Law E A s k) (D : Data E s ps vs) (q t : P)
    (d : Nat) :
    let g := fun x => flag (rich F ps d x q t)
    d*d*(total vs g * total vs g) ≤ d*d*total vs g + 2*pairs vs (cost F ps q t) := by
  intro g
  let w := cost F ps q t
  have a : total vs (fun x => total vs (fun y => d*d*(g x*g y))) ≤
      total vs (fun x => total vs (fun y =>
        d*d*(flag (y=x)*g y) + w x y + w y x)) := by
    apply mon; intro x _; apply mon; intro y _
    by_cases m : rich F ps d x q t
    · by_cases n : rich F ps d y q t
      · by_cases e : x=y
        · subst y; simp [g,flag,m]; omega
        simp only [g,flag,ite_eq_left m,ite_eq_left n,Nat.mul_one]
        rcases L.sys.total m.1.1 n.1.1 e with z|z
        · have : d*d ≤ w x y := oneWay m n z
          omega
        have : d*d ≤ w y x := oneWay n m z
        omega
      simp [g,flag,n]
    simp [g,flag,m]
  have diag : total vs (fun x => total vs (fun y => flag (y=x)*g y)) = total vs g :=
    Dye.eq fun _ m => onlyOne m D.vertices g
  simp only [Dye.add,scale,Trace.scaleR] at a
  have dx : total vs (fun x => total vs (fun y => flag (y=x) * g y)) = total vs g := diag
  rw [dx,← swap vs vs w] at a
  unfold pairs
  change _ ≤ _ + 2*total vs (fun x => total vs (w x))
  omega

theorem budget (L : Law E A s k) (D : Data E s ps vs) (hk : 7 ≤ k) :
    pairs ps (fun q t => pairs vs (cost F ps q t)) ≤ ps.length*ps.length*h := by
  unfold pairs cost
  rw [Nat.mul_assoc,← Dye.const]
  apply mon; intro q _
  have e : ∀ t, total vs (fun x => total vs (fun y => pairs ps
      (fun a r => flag (Move F q a t r x y)))) =
      total ps (fun a => total vs (fun x => total vs (fun y =>
        total ps (fun r => flag (Move F q a t r x y))))) := by
    intro t
    rw [swap ps vs]; apply Dye.eq; intro x _
    exact swap vs ps _
  simp only [e]
  rw [swap,← Dye.const]
  exact mon fun a _ => slotCost L D hk q a

end Bridge.Clean.Time.Nest.Scale
