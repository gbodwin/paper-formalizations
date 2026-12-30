import SamplePay
set_option autoImplicit false
namespace Bridge.Clean.Hop.Packing
open Dye Core
variable {P V X : Type} {s t : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p H k L B T h d M : Nat}

variable {w : V → Nat}

theorem upper (nd : s.Nodup) (nv : vs.Nodup) (inside : ∀ z ∈ s, z.2 ∈ vs)
    (f : P → Nat) (w g : V → Nat)
    (next : ∀ z ∈ s, f z.1=0 → w z.2 ≤ g z.2) :
    d*(paid s d M w f).length ≤ 8*min M (total vs g) := by
  let a := paid s d M w f
  have n : a.Nodup := nd.sublist sub
  have incl : ∀ z ∈ a, z ∈ s := fun _ m => (sel.mp m).1
  rw [show 8*min M (total vs g)=min (8*M) (8*total vs g) by omega]
  apply Nat.le_min.mpr; constructor
  · by_cases h : a=[]
    · change d*a.length ≤ _; simp [h]
    obtain ⟨z,m⟩ := List.exists_mem_of_ne_nil _ h
    have sub' : a ⊆ live s f := fun y u => sel.mpr ⟨incl _ u,(sel.mp u).2.1⟩
    exact Nat.le_trans (Nat.mul_le_mul_left _ (n.length_le_of_subset sub')) (sel.mp m).2.2.1
  have count' := Time.Nest.totalMass nv (f:=Prod.snd) (l:=a)
    (fun _ m => inside _ (incl _ m))
  change d*a.length ≤ _
  rw [← count',← scale,← scale]
  apply mon
  intro x _
  change d*(fiber a x).length ≤ _
  by_cases b : fiber a x=[]
  · simp [b]
  obtain ⟨z,m⟩ := List.exists_mem_of_ne_nil _ b
  obtain ⟨mz,rfl⟩ := sel.mp m
  have ne : (fiber a z.2).Nodup := n.sublist sub
  have inc' : fiber a z.2 ⊆ live (fiber s z.2) f := by
    intro y my
    obtain ⟨u,v⟩ := sel.mp my
    exact sel.mpr ⟨sel.mpr ⟨incl _ u,v⟩,(sel.mp u).2.1⟩
  have t := sel.mp mz
  exact Nat.le_trans (Nat.mul_le_mul_left _ (ne.length_le_of_subset inc'))
    (Nat.le_trans t.2.2.2 (Nat.mul_le_mul_left _ (next _ t.1 t.2.1)))

/-- Truncating the new mass at the old mass still preserves one sixteenth
of the matched tickets in expectation, even with correlated targets. -/
theorem growth (nd : s.Nodup) (nv : vs.Nodup) (inside : ∀ z ∈ s, z.2 ∈ vs)
    (a : Ticket s ps d M w) (g : (P → Nat) → V → Nat)
    (next : ∀ f z, z ∈ s → f z.1=0 → w z.2 ≤ g f z.2) :
    d^ps.length * s.length ≤ 16*sumD d ps (fun f => min M (total vs (g f))) := by
  have c := sMon d ps (fun f => upper (d:=d) (M:=M) nd nv inside f w (g f) (next f))
  rw [sScale,sScale] at c
  have b := sampled a
  rw [Nat.mul_assoc] at b
  omega

end Bridge.Clean.Hop.Packing
