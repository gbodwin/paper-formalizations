import GapLedger
set_option autoImplicit false
namespace Bridge.Clean.Hop.Gap
open Dye Core Time.Nest Time.Nest.Scale Time.Nest.Scale.Six
variable {P V X : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p H k b T h d : Nat}
  {q a t r : P} {x y z u v : V} {F : Levels s E A b h} {f : P → Nat} {l : List P}

def openHit (F : Levels s E A b h) (i : Time.Nest.Hit P V) :=
  ∃ a, Wide F i.1.2 i.1.1 a i.2.1

theorem point (D : Data E s ps vs) (o : Strict A) (F : Levels s E A b h)
    (i : Time.Nest.Hit P V) :
    2^ps.length * flag (openHit F i) ≤
      4*sumD 2 ps (fun f => flag (bright F f i)) := by
  by_cases y : openHit F i
  · rw [show flag (openHit F i)=1 by simp [flag,y],Nat.mul_one]
    obtain ⟨a,w⟩ := y
    have m := D.row (a,i.1.2) w.m.2
    have n := D.row (i.2.1,i.1.2) w.n.2
    have ne : a≠i.2.1 := fun e => o.irr _ (e ▸ w.atime)
    have b := condition m (by decide : 0 ∈ List.range 2)
      (fun f => flag (paint f i.2.1 1 a=0 ∧ paint f i.2.1 1 i.2.1=1))
    have z : ∀ f : P → Nat, flag (paint (paint f a 0) i.2.1 1 a=0 ∧
        paint (paint f a 0) i.2.1 1 i.2.1=1) = 1 := by
      intro f; simp [flag,away _ _ ne]
    rw [funext z,sConst,Nat.mul_one] at b
    simp only [away _ _ ne,same,and_true] at b
    have c := condition n (by decide : 1 ∈ List.range 2) (fun f => flag (f a=0))
    simp only [away _ _ ne] at c
    simp only [show ∀ p : Prop, flag p * flag p = flag p by
      intro p; unfold flag; split <;> decide] at b
    rw [b,c,← Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    apply sMon
    intro f
    by_cases h : f i.2.1=1 ∧ f a=0
    · have t : bright F f i := ⟨h.1,a,h.2,w⟩
      simp [flag,h.1,h.2,t]
    unfold flag; split <;> split <;> split <;> simp_all
  simp [flag,y]

theorem mean (D : Data E s ps vs) (o : Strict A) (free : ∀ j, Free E A j)
    (F : Levels s E A b h) :
    count (meets s A) (openHit F) ≤ 4*(ps.length*ps.length+s.length) := by
  have m := mon (s:=meets s A) (fun i _ => point D o F i)
  rw [scale,flags,scale,← sSwap] at m
  have a := sMon 2 ps (F:=fun f => total (meets s A) (fun i => flag (bright F f i)))
    (G:=fun _ => ps.length*ps.length+s.length)
    (fun f => by rw [flags]; exact ledger D o free F f)
  rw [sConst] at a
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<2) (n:=ps.length))
  rw [Nat.mul_left_comm _ 4]
  exact Nat.le_trans m (Nat.mul_le_mul_left _ a)

end Bridge.Clean.Hop.Gap
