import Painting
set_option autoImplicit false
namespace Bridge.Clean.Origin
open Dye
variable {P V X : Type} {s t : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs xs : List V} {p n T k h D : Nat} {x y z : P × V}

theorem sPlus (h : Nat) (vs : List V) (f g : (V → Nat) → Nat) :
    sumD h vs (fun c => f c + g c) = sumD h vs f + sumD h vs g := by
  induction vs generalizing f g with
  | nil => rfl
  | cons a l ih => simp only [sumD,Dye.add,ih]

theorem markMean (ph : 0<h) {v : V} (m : v ∈ vs) :
    h * sumD h vs (fun f => flag (f v=0)) = h^vs.length := by
  simpa only [sConst,Nat.mul_one] using
    (condition m (List.mem_range.mpr ph) (fun _ => 1)).symm

def sole (s : Rows P V) (f : V → Nat) (x : P × V) :=
  f x.2=0 ∧ ∀ z ∈ s, z.1=x.1 → f z.2=0 → z=x

theorem oneMark (d : Data E s ps vs) (ph : 0<h) (m : x∈s)
    (cap : 2*mass s Prod.fst x.1 ≤ h) :
    h^vs.length ≤ 2*(h*sumD h vs (fun f => flag (sole s f x))) := by
  let l := select s (fun z => z.1=x.1)
  let g := fun f : V → Nat => flag (sole s (paint f x.2 0) x)
  have basic : ∀ f, 1 ≤ g f + total l (fun z => flag (f z.2=0)) := by
    intro f
    by_cases bad : ∃ z∈l, f z.2=0
    · obtain ⟨z,u,v⟩ := bad
      have a : 0 < count l (fun w => f w.2=0) :=
        List.length_pos_of_mem (sel.mpr ⟨u,v⟩)
      rw [flags]; omega
    have ok : sole s (paint f x.2 0) x := by
      refine ⟨same _ _ _,?_⟩
      intro z a b c
      by_cases e : z.2=x.2
      · exact Prod.ext b e
      rw [away _ _ e] at c
      exact False.elim (bad ⟨z,sel.mpr ⟨a,b⟩,c⟩)
    simp [g,flag,ok]
  have a := sMon h vs basic
  rw [sConst,Nat.mul_one,sPlus,sSwap] at a
  have q := Nat.mul_le_mul_left h a
  rw [Nat.mul_add,←scale,Dye.eq (g:=fun _ => h^vs.length)
    (fun z hz => markMean ph (d.col z (sel.mp hz).1)),Dye.const] at q
  have e : sumD h vs g = h*sumD h vs (fun f => flag (sole s f x)) := by
    rw [show g=(fun f => flag (sole s (paint f x.2 0) x)) from rfl,
      condition (d.col x m) (List.mem_range.mpr ph) (fun f => flag (sole s f x))]
    congr 2
    funext f
    by_cases u : sole s f x
    · simp [flag,u,u.1]
    simp [flag,u]
  change 2*l.length ≤ h at cap
  rw [e] at q
  have b := Nat.mul_le_mul_right (h^vs.length) cap
  rw [Nat.mul_assoc] at b
  unfold l at b
  apply Nat.le_of_mul_le_mul_left _ ph
  rw [Nat.mul_left_comm h 2]
  omega
end Bridge.Clean.Origin
