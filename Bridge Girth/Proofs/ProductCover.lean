import ProductColor
set_option autoImplicit false
namespace Bridge.Clean.Network
open Offline Offline.Cut Sampling Dye
open scoped Classical
variable {P V W I : Type} {s : Rows P V} {E : Edge P V} {color : P → I}
    {L : I → Nat → W → Prop} {ps : List P} {vs : List V} {ws : List W}
    {t k b : Nat} {r : P} {x : V} {y : W} {f : W → V → Prop}
open Node
variable {C : List (Link P V W)} {a u : Node P V W}
open Hop Hop.Core Distance Distance.Online
variable {d n J T q m v B l : Nat}

theorem cover (D : Data E s ps vs) (p : 0<d) (u : d≤ps.length)
    (b : ∀ x∈vs, 4*d≤mass s Prod.snd x) :
    ∃ (f : P → Nat) (pts : List (Nat × V)),
      Fits ps (List.range d) (ps.length/d) (ps.length/d+1) f ∧
      Covered s f (List.range d) pts ∧ vs.length*d ≤ 2*pts.length := by
  let pool := table (List.range d) (fun _ => vs)
  obtain ⟨f,a⟩ := assign D.labels p u
  have H : ∀ z∈pool, z.1∈List.range d := fun _ i => (member.mp i).1
  obtain ⟨g,c,e⟩ := balanced D.labels a s H (k:=4*d) (fun x i => by
    change _≤(select ps _).length
    rw [dimCol D]
    exact b _ (member.mp i).2)
  let pts := select pool (Seen s g)
  refine ⟨g,pts,c,⟨sub.nodup (tableND List.nodup_range (fun _ _ => D.vertices)),
    fun z i => ⟨H _ (sel.mp i).1,(sel.mp i).2⟩⟩,?_⟩
  let k := 4*d*(ps.length/d)
  have h : 2*ps.length≤k := by
    have r := Nat.lt_mul_div_succ ps.length p
    rw [Nat.mul_add,Nat.mul_one] at r
    have b := Nat.mul_le_mul_left d ((Nat.le_div_iff_mul_le p).mpr (by simpa using u : 1*d≤ps.length))
    rw [Nat.mul_one] at b
    unfold k
    rw [Nat.mul_assoc]
    omega
  have pos : 0<k := by omega
  have sz : pool.length=vs.length*d := by simp [pool,Sampling.size,Dye.const,Nat.mul_comm]
  rw [sz] at e
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [← Nat.mul_assoc k 2,Nat.mul_comm k 2]
  exact Nat.le_trans e (Nat.mul_le_mul_right _ (by omega : k+2*ps.length≤2*k))
end Bridge.Clean.Network
