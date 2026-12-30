import OriginPairs
set_option autoImplicit false
namespace Bridge.Clean.Origin
open Dye
variable {P V X : Type} {s t : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs xs : List V} {p n T k h D : Nat} {x y z : P × V}

def First (E : Edge P V) (s : Rows P V) (xs : List V) :=
  ∀ z ∈ s, ∃ x ∈ s, x.2∈xs ∧ precedes E x z ∧ (∀ w∈s, w.1=z.1 → w.2∈xs → w=x)

theorem sourced (d : Data E s ps vs) (f : V → Nat) :
    First E (select s (kept E s f)) (select vs (fun v => f v=0)) := by
  intro z m
  obtain ⟨x,i,j⟩ := (sel.mp m).2
  obtain ⟨a,b⟩ := sel.mp i
  exact ⟨x,sel.mpr ⟨a,x,sel.mpr ⟨a,rfl,.inl rfl⟩,j⟩,sel.mpr ⟨d.col x a,j.1⟩,
    b,fun w u e h => j.2 w (sel.mp u).1 (e.trans b.1.symm) (sel.mp h).2⟩

theorem cost (ph : 0<h) (vs : List V) (D : Nat) :
    sumD h vs (fun f => h*D*count vs (fun v => f v=0)) = h^vs.length*(vs.length*D) := by
  rw [sScale,Nat.mul_comm h D,Nat.mul_assoc]
  simp only [←flags]
  rw [sSwap,←scale,Dye.eq (g:=fun _ => h^vs.length) (fun _ i => markMean ph i),Dye.const]
  ac_rfl

theorem extract (d : Data E s ps vs) (ph : 0<h)
    (lo : ∀ y∈s, h ≤ 256*mass s Prod.fst y.1)
    (cap : ∀ x∈s, 2*mass s Prod.fst x.1 ≤ h)
    (large : T ≤ 16*s.length) (col : vs.length*D ≤ 4*T) :
    ∃ t xs, t.Sublist s ∧ xs.Sublist vs ∧ First E t xs ∧
      4*T + h*D*xs.length ≤ 131072*t.length := by
  apply Classical.byContradiction
  intro no
  have a : ∀ f, 131072*count s (kept E s f) + 1 ≤
      4*T + h*D*count vs (fun v => f v=0) :=
    fun f => Nat.lt_of_not_ge (fun e => no ⟨_,_,sub,sub,sourced d f,e⟩)
  have b := sMon h vs a
  rw [sPlus,sScale,sConst,sPlus,sConst,cost ph,Nat.mul_one,Nat.mul_left_comm _ 4] at b
  have i := average d ph lo cap
  have j := Nat.mul_le_mul_left (h^vs.length) large
  rw [Nat.mul_left_comm _ 16] at j
  have l := Nat.mul_le_mul_left (h^vs.length) col
  rw [Nat.mul_left_comm _ 4] at l
  have : 0<h^vs.length := Nat.pow_pos ph
  omega

end Bridge.Clean.Origin
