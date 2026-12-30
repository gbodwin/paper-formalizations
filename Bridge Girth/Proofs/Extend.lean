import Discount
set_option autoImplicit false
namespace Bridge.Clean.Hop.Cone
open Dye
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p k T m L H i j c : Nat} {r q a : P} {x y z : V}
variable {U : P × V → Int} {B : P × V → Nat} {G : Graph V} {l d : Nat}

def candidate (s : Rows P V) (vs : List V) (E : Edge P V)
    (B : P × V → Nat) (r : P) (y : V) (k : Nat) :=
  (vs.length+1)*total vs (fun z => B (r,z)) ≤ k ∨
    ∃ x d m, inc s r x ∧ Trip (reduced E B vs.length r) x y d m ∧
      (vs.length+1)*B (r,x)+d ≤ k

theorem least (f : Nat → Prop) (k : Nat) (h : f k) :
    ∃ i, f i ∧ ∀ j, f j → i ≤ j := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases g : ∃ l, l<k ∧ f l
    · obtain ⟨l,lt,m⟩ := g; exact ih l lt m
    exact ⟨k,h,fun j p => Nat.le_of_not_gt (fun lt => g ⟨j,lt,p⟩)⟩

theorem extend (D : Data E s ps vs) (test : TestPrices E B vs.length) :
    ∃ U, Wins E ps U := by
  let N := vs.length+1
  let cap := fun r => N*total vs (fun z => B (r,z))
  let cert := fun r y => least (candidate s vs E B r y) (cap r) (.inl (Nat.le_refl _))
  let f := fun r y => Classical.choose (cert r y)
  have spec : ∀ r y, candidate s vs E B r y (f r y) ∧
      ∀ k, candidate s vs E B r y k → f r y ≤ k :=
    fun r y => Classical.choose_spec (cert r y)
  have own : ∀ r y, inc s r y → f r y = N*B (r,y) := by
    intro r y my
    apply Nat.le_antisymm
    · exact (spec r y).2 _ (.inr ⟨y,0,0,my,.stay _,Nat.le_refl _⟩)
    rcases (spec r y).1 with high|⟨x,d,m,mx,t,h⟩
    · exact Nat.le_trans (Nat.mul_le_mul_left N (Time.Trace.lower
        (g := fun z => B (r,z)) (show y ∈ vs from D.col _ my))) high
    exact Nat.le_trans (stable D test mx my t) h
  have arc : ∀ r x y d, reduced E B vs.length r x y d → f r y ≤ f r x + d := by
    intro r x y d step
    apply (spec r y).2
    rcases (spec r x).1 with h|⟨z,b,m,mz,t,le⟩
    · exact .inl (by omega)
    exact .inr ⟨z,b+d,m+1,mz,append t (.go step (.stay _)),by omega⟩
  refine ⟨fun z => (f z.1 z.2 : Int),?_⟩
  intro r x y e
  obtain ⟨mx,my⟩ := D.sys.support e.1
  have h := test.1 e
  have t := Nat.mul_lt_mul_of_pos_left h (Nat.succ_pos vs.length)
  have eqx := own r x mx
  have eqy := own r y my
  change N*B (r,x)<N*B (r,y) at t
  have pos : 0 < price B r x y := by unfold price; omega
  have len : N*price B r x y = N*B (r,y)-N*B (r,x) := Nat.mul_sub _ _ _
  have a : 0 < N*price B r x y := Nat.mul_pos (Nat.succ_pos _) pos
  simp only [rise]
  refine ⟨by omega,?_⟩
  intro q _ ne
  have c := arc q x y (N*price B r x y-1)
    ⟨_,⟨r,Ne.symm ne,e,rfl⟩,Nat.sub_add_cancel a⟩
  omega

theorem exactTest (D : Data E s ps vs) :
    (∃ B, TestPrices E B vs.length) ↔ ¬ Blocked E ps vs := by
  rw [← alternative D]
  exact ⟨fun ⟨_,test⟩ => extend D test,fun ⟨_,w⟩ => ⟨_,sufficient D w _⟩⟩

end Bridge.Clean.Hop.Cone
