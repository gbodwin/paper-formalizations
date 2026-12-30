import OriginDisplay
set_option autoImplicit false
namespace Bridge.Clean.Wing
open Dye Origin
variable {X Y Z : Type} {s : List X} {l : List Y} {h d : Nat}

def avoids (x : Y) (b : List Y) (f : Y → Nat) :=
  f x=0 ∧ ∀ z∈b, f z≠0

theorem probability {x : Y} {b : List Y} (m : x∈l)
    (out : x∉b) (subB : b ⊆ l) (ph : 0<h) (cap : 2*b.length≤h) :
    h^l.length ≤ 2*(h*sumD h l (fun f => flag (avoids x b f))) := by
  let g := fun f : Y → Nat => flag (avoids x b (paint f x 0))
  have basic : ∀ f, 1 ≤ g f + total b (fun z => flag (f z=0)) := by
    intro f
    by_cases bad : ∃ z∈b, f z=0
    · obtain ⟨z,u,v⟩ := bad
      have a : 0 < count b (fun w => f w=0) := List.length_pos_of_mem (sel.mpr ⟨u,v⟩)
      rw [flags]; omega
    have ok : avoids x b (paint f x 0) := by
      refine ⟨same _ _ _,?_⟩
      intro z a c
      rw [away _ _ (show z≠x from fun e => out (e ▸ a))] at c
      exact bad ⟨z,a,c⟩
    simp [g,flag,ok]
  have a := sMon h l basic
  rw [sConst,Nat.mul_one,sPlus,sSwap] at a
  have q := Nat.mul_le_mul_left h a
  rw [Nat.mul_add,←scale,Dye.eq (g:=fun _ => h^l.length)
    (fun z hz => markMean ph (subB hz)),Dye.const] at q
  have e : sumD h l g = h*sumD h l (fun f => flag (avoids x b f)) := by
    unfold g
    rw [condition m (List.mem_range.mpr ph) (fun f => flag (avoids x b f))]
    congr 2
    funext f
    by_cases u : avoids x b f
    · simp [flag,u,u.1]
    simp [flag,u]
  rw [e] at q
  have j := Nat.mul_le_mul_right (h^l.length) cap
  rw [Nat.mul_assoc] at j
  apply Nat.le_of_mul_le_mul_left _ ph
  rw [Nat.mul_left_comm h 2]
  omega

theorem oneKey (f : X → Y) (B : X → List Y) (ph : 0<h)
    (ok : ∀ x∈s, f x∈l ∧ f x∉B x ∧ B x ⊆ l ∧ 2*(B x).length ≤ h) :
    ∃ t, List.Sublist t s ∧ s.length≤2*(h*t.length) ∧
      ∀ x∈t, ∀ z∈t, f z∉B x := by
  let keep := fun (g : Y → Nat) x => avoids (f x) (B x) g
  have a := mon (s:=s) (fun x m => probability (ok x m).1 (ok x m).2.1
    (ok x m).2.2.1 ph (ok x m).2.2.2)
  rw [Dye.const,scale,scale,←sSwap] at a
  apply Classical.byContradiction
  intro no
  have bound : ∀ g, 2*(h*total s (fun x => flag (keep g x))) + 1 ≤ s.length := by
    intro g
    rw [flags]
    apply Nat.lt_of_not_ge
    intro ge
    apply no
    refine ⟨_,sub,ge,?_⟩
    intro x i z j p
    exact (sel.mp i).2.2 _ p (sel.mp j).2.1
  have b := sMon h l bound
  rw [sPlus,sScale,sScale,sConst,sConst,Nat.mul_one,Nat.mul_comm _ s.length] at b
  have : 0<h^l.length := Nat.pow_pos ph
  unfold keep at b
  omega
end Bridge.Clean.Wing
