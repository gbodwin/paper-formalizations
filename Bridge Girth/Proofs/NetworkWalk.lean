import NetworkModel
set_option autoImplicit false
namespace Bridge.Clean.Network
open Offline Offline.Cut Sampling Dye
open scoped Classical
variable {P V W I : Type} {s : Rows P V} {E : Edge P V} {color : P → I}
    {L : I → Nat → W → Prop} {ps : List P} {vs : List V} {ws : List W}
    {t k b : Nat} {r : P} {x : V} {y : W} {f : W → V → Prop}
open Node
variable {C : List (Link P V W)} {a u : Node P V W}

def push {X : Type} (x : X) (v : Nat → X) : Nat → X
| 0 => x
| i+1 => v i

theorem decodeTail (w : Walk (Arc s E color L t f) (.inp y x) (.dst r) k b) :
    ∃ (v : Nat → V) (z : Nat → W), 0<b ∧ v 0=x ∧ z 0=y ∧
    (inc s r (v (b-1)) ∧ L (color r) (t-1) (z (b-1))) ∧
    (∀ i, i+1<b → ∃ q j, E q (v i) (v (i+1)) ∧ j+1<t ∧
      L (color q) j (z i) ∧ L (color q) (j+1) (z (i+1))) ∧
    ∀ i, i<b → ¬ f (z i) (v i) := by
  induction k using Nat.strongRecOn generalizing x y b with
  | ind k ih =>
    cases w with
    | step e w =>
      cases e with
      | gate _ _ ok =>
        cases w with
        | step e w =>
          cases e with
          | exit m l =>
            cases w with
            | nil => exact ⟨fun _ => x,fun _ => y,by simp [toll],rfl,rfl,⟨m,l⟩,
                fun i h => by simp [toll] at h,fun _ _ => ok⟩
            | step e _ => cases e
          | step e j l h =>
            obtain ⟨v,z,p,eq,eq',last,nxt,safe⟩ := ih _ (by omega) w
            simp only [toll,Nat.zero_add,Nat.one_add]
            refine ⟨push x v,push y z,by omega,rfl,rfl,?_,?_,?_⟩
            · rw [← Nat.sub_add_cancel p]
              exact last
            · intro i a
              cases i with
              | zero => exact ⟨_,_,by simpa [push,eq] using e,j,l,by simpa [push,eq'] using h⟩
              | succ i => exact nxt i (by omega)
            · intro i a
              cases i with
              | zero => exact ok
              | succ i => exact safe i (by omega)

theorem decode (w : Walk (Arc s E color L t f) (.src r) (.dst r) k b) :
    ∃ (v : Nat → V) (z : Nat → W), Cut.Route s E color L t r b v z ∧ ∀ i, i<b → ¬ f (z i) (v i) := by
  cases w with
  | step e w =>
    cases e with
    | enter m l =>
      obtain ⟨v,z,h,i,j,a,c,d⟩ := decodeTail w
      simp only [toll,Nat.zero_add]
      exact ⟨v,z,⟨h,by rw [i,j];exact ⟨m,l⟩,a,c⟩,d⟩
end Bridge.Clean.Network
