prelude
import Joint47
namespace Duo47
open JointCover LocalGraph Event38 Branch38 Corrected
variable {x r q c W a f N T t : Nat}
theorem printed_ratio (hx : 0 < x) (ha : 0 < a)
    (hw : f*x^10 ≤ W) (hq : q ≤ r*(x+1)^4)
    (limit : 96*a*r*c*cost N T ≤ x^5) :
    f*((x+1)*(round (2*q*c)*cost N T)) ≤ floorLoad W a := by
  apply Nat.le_of_mul_le_mul_left _ ha
  apply Nat.le_trans _ (Nat.le_trans hw (floor_ok ha))
  have h : round (2*q*c) ≤ 3*(q*c) := by unfold round;rw [Nat.mul_assoc 2];omega
  have e : (x+1)^5 ≤ 32*x^5 := by
    simpa only [Nat.mul_pow] using Nat.pow_le_pow_left (show x+1 ≤ 2*x by omega) 5
  calc
    _ ≤ a*(f*((x+1)*((3*(r*(x+1)^4*c))*cost N T))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ (Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hq))))))
    _ = f*((3*a*r*c*cost N T)*(x+1)^5) := by rw [Nat.pow_succ (x+1) 4];ac_rfl
    _ ≤ f*((3*a*r*c*cost N T)*(32*x^5)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ e)
    _ = f*((96*a*r*c*cost N T)*x^5) := by rw [show 96=3*32 by rfl];ac_rfl
    _ ≤ f*(x^5*x^5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ limit)
    _ = f*x^10 := by rw [← Nat.pow_add]

variable {J U F : Type} [DecidableEq U] [DecidableEq F] [DecidableEq J]
 {n : J → Nat} {v : ∀ i, V (n i) → U} {S : J → U → Bool} {phys : F → U × U}
 {G input K : List F} {js : List J} {h L k j B : Nat}
 {s : Solvers n U F} {P Q : J → Nat}

theorem scaled {nodes : List U}
    (setup : Setup phys v G js S q h W L c N k j)
    (sol : Contract phys v G js L c q W N B s)
    (win : ∀ i ∈ js, Event38.Window (n i) N W a T (P i) (Q i))
    (hv : ∀ z, z ∈ nodes) (nd : input.Nodup) (sp : Host.Split input K G)
    (inj : ∀ e e', phys e = phys e' → e = e')
    (hx : 0 < x) (ha : 0 < a) (hn : nodes.length ≤ (x+1)^(20*t))
    (hw : f*x^10 ≤ W) (hq : q ≤ r*(x+1)^4)
    (limit : 96*a*r*c*cost N T ≤ x^5)
    (hf : 1 ≤ f) (hr : 1 ≤ 80*T*L) :
    risk ((run phys v G js L c q k W P Q s).map fun H => unite input K (js.flatMap H))
      (fun Y => Rounding.result phys input Y f ((80*T*L)^(40*t+2))
        (K.length + nodes.length*(q*W)*L)) (loss js.length B) (N^5) := by
  have hc : 0 < 2*q*c := Nat.mul_pos (Nat.mul_pos (by decide) setup.hq) setup.hc
  have hc' : 0 < round (2*q*c) := by unfold round;omega
  have hJ : 0 < cost N T := by
    unfold cost WalkMix.costLimit WalkMix.allowance cap LocalGraph.bits
    omega
  exact fdspanner setup sol win hv nd sp inj (by omega : 1 < x+1) hn
    (printed_ratio hx ha hw hq limit) hf (Nat.mul_pos hc' hJ) hr
end Duo47
