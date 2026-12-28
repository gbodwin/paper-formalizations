import RestorableShortestPaths.ScheduleWire

/-! # Preprocessing ports and their physical time slots

Layers are processed consecutively. In a layer a node broadcasts its
current label through the final neighbor exchange, then a stream of field
coefficients, then its shrinking-ball test bits. Phases and bit widths are
public and independent of the random inputs. A silent seed packet occupies
the same reserved slot.
-/

namespace RestorableShortestPaths.Schedule.Setup

open Parameters Padding.Flood
variable {n m a c d C : Nat}
abbrev Alpha (n m a c d C : Nat) := Wire.setupAlphabet n m a c d C
def stride (n a c d : Nat) := 2*radius n d+degree n a c+d+2

theorem blocks (n a c d : Nat) : Private.layerCount n c*stride n a c d = setup n a c d := rfl

def word {q : Nat} (A : Ports n) (b : Nat) (raw : Delays n q) (t : Nat) (v : Fin n) :
    Fin ((b*q.log2+1)*n) :=
  ⟨run A n (label b raw) t v,(below_initial ..).trans_lt (label_bound b raw v)⟩

def inject (X : Nat) {p : Nat} (hp : p ≤ X) (z : Fin p) := Binary.vertexCode (Fin.castLE hp z)
theorem recover {X p : Nat} (hp : p ≤ X) (z : Fin p) :
    Label.readID X (inject X hp z) = some (Fin.castLE hp z) := Label.readID_code _

theorem label_le : (radius n d+1)*n ≤ Alpha n m a c d C := (Nat.le_max_left ..).trans (Nat.le_max_right ..)
theorem field_le : modulus n m a c C ≤ Alpha n m a c d C := (Nat.le_max_right ..).trans (Nat.le_max_right ..)
theorem bit_le : 2 ≤ Alpha n m a c d C := Nat.le_max_left ..

variable [NeZero n]

def layer (A : Ports n) (i : Fin (Private.layerCount n c))
    (x : Private.Draw n (degree n a c) (rawWidth n m a c C) c)
    (d : Nat) (v : Fin n) (t : Nat) : Option Binary.Bits :=
  let R := radius n d
  let k := degree n a c
  let raw := Padding.Execution.decode x.1 i
  let f := formed A (2*d+1) raw
  let localSeed := fun u : Fin n => Private.seedTape (N := modulus n m a c C) x.2 (finProdFinEquiv (i,u))
  if t ≤ R then
    let z := word A (2*d+1) raw t v
    some (inject _ (show _ ≤ Alpha n m a c d C by simpa only [Nat.log2_two_pow,radius] using
      (label_le (n := n) (m := m) (a := a) (c := c) (d := d) (C := C))) z)
  else if t < R+1+(R+k) then
    (signal f localSeed (t-(R+1)) v).map fun z =>
      inject (Alpha n m a c d C) field_le ((ZMod.finEquiv _).symm z)
  else if t < stride n a c d then
    some (inject (Alpha n m a c d C) bit_le (if Padding.Local.test A f.root (t-(2*R+k+1)) v then (1 : Fin 2) else 0))
  else none

theorem wire_width (A : Ports n) (i : Fin (Private.layerCount n c))
    (x : Private.Draw n (degree n a c) (rawWidth n m a c C) c) (d : Nat) (v : Fin n) (t : Nat)
    (bs : Binary.Bits) (he : layer A i x d v t = some bs) : bs.length = ell (Alpha n m a c d C) := by
  by_cases h₁ : t ≤ radius n d
  · simp only [layer,ite_eq_left h₁,Option.some.injEq] at he
    subst bs
    exact Binary.vertex_width _
  · by_cases h₂ : t < radius n d+1+(radius n d+degree n a c)
    · simp only [layer,ite_eq_right h₁,ite_eq_left h₂,Option.map_eq_some_iff] at he
      obtain ⟨_,_,rfl⟩ := he
      exact Binary.vertex_width _
    · by_cases h₃ : t < stride n a c d
      · simp only [layer,ite_eq_right h₁,ite_eq_right h₂,ite_eq_left h₃,Option.some.injEq] at he
        subst bs
        exact Binary.vertex_width _
      · simp [layer,h₁,h₂,h₃] at he

theorem seed_slot (A : Ports n) (i : Fin (Private.layerCount n c))
    (x : Private.Draw n (degree n a c) (rawWidth n m a c C) c)
    (d : Nat) (v : Fin n) (j : Fin (degree n a c)) :
    let raw := Padding.Execution.decode x.1 i
    let f := formed A (2*d+1) raw
    let R := radius n d
    let t := R+1+(f.depth v+j.val)
    t < stride n a c d ∧
      layer A i x d v t = (signal f
        (fun u => Private.seedTape (N := modulus n m a c C) x.2 (finProdFinEquiv (i,u)))
        (f.depth v+j.val) v).map (fun z => inject (Alpha n m a c d C) field_le ((ZMod.finEquiv _).symm z)) := by
  intro raw f R t
  have hdv : f.depth v ≤ R := by
    simpa only [f,formed,raw,R,radius,Nat.log2_two_pow] using depth_bound A (2*d+1) raw v
  have hj := j.isLt
  have h₁ : ¬t ≤ R := by dsimp [t];omega
  have h₂ : t < R+1+(R+degree n a c) := by dsimp [t];omega
  refine ⟨by unfold stride;change t < 2*R+degree n a c+d+2;omega,?_⟩
  simp only [layer,show ¬ t ≤ radius n d from h₁,ite_false,show t < radius n d+1+(radius n d+degree n a c) from h₂,ite_true]
  rw [show t-(radius n d+1)=f.depth v+j.val by dsimp [t,R];omega]

end RestorableShortestPaths.Schedule.Setup

