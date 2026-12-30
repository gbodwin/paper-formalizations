import PackTicket
set_option autoImplicit false
namespace Bridge.Clean.Hop.Packing
open Dye Core
variable {P V X : Type} {s t : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p H k L B T h d M : Nat}

variable {S : V → Prop}

theorem waste (nd : s.Nodup) (I : V → List P)
    (len : ∀ z ∈ s, (I z.2).length ≤ L)
    (dense : ∀ z ∈ s, (8*h+4)*L ≤ mass s Prod.snd z.2) :
    (8*h+4)*count s (fun z => z.1 ∈ I z.2) ≤ s.length := by
  let t := select s (fun z => z.1 ∈ I z.2)
  obtain ⟨l,n,_,cover⟩ := distinctCover (s.map Prod.snd)
  have own : ∀ z ∈ s, z.2 ∈ l := fun _ m => cover (List.mem_map_of_mem m)
  have a := Time.Nest.totalMass (l:=t) (f:=Prod.snd) n (fun _ m => own _ (sel.mp m).1)
  change (8*h+4)*t.length ≤ _
  rw [← a,← Time.Nest.totalMass n own,← scale]
  apply mon
  intro x _
  by_cases e : ∃ z ∈ s, z.2=x
  · obtain ⟨z,m,rfl⟩ := e
    apply Nat.le_trans _ (dense _ m)
    apply Nat.mul_le_mul_left
    apply Nat.le_trans _ (len _ m)
    apply Nat.le_trans _ (Interior.deleted nd z.2 (I z.2))
    apply (sub.nodup (sub.nodup nd)).length_le_of_subset
    intro y my
    obtain ⟨i,p⟩ := sel.mp my
    obtain ⟨j,q⟩ := sel.mp i
    exact sel.mpr ⟨j,p,p ▸ q⟩
  have no : select t (fun z => z.2=x)=[] := List.eq_nil_iff_forall_not_mem.mpr
    (fun y m => e ⟨y,(sel.mp (sel.mp m).1).1,(sel.mp m).2⟩)
  simp [mass,count,no]

theorem expensive {a b c u v q : Nat} (ph : 0<h) (w : (8*h+4)*q ≤ a)
    (i : u+c+q=a) (j : v+c=b) 
     (no : ¬(2*h*((a+b)-(u+v)) ≤ u)) :
    a ≤ 8*h*c := by
  have g := Nat.lt_of_not_ge no
  rw [show a+b-(u+v)=2*c+q by omega,Nat.mul_add,
      show 2*h*(2*c)=4*h*c by ac_rfl] at g
  rw [Nat.add_mul] at w
  have l : c ≤ h*c := Nat.le_mul_of_pos_left _ ph
  rw [Nat.mul_assoc 8] at w
  rw [Nat.mul_assoc 4,Nat.mul_assoc 2] at g
  rw [Nat.mul_assoc 8]
  omega

end Bridge.Clean.Hop.Packing
