import RestorableShortestPaths.ScheduleSetup

/-! # Read back the clock from each node's local preprocessing transcript

The clock reads only the given vertex and its layer/round indices. All
root IDs, tested radii, depths and coefficients come from binary records.
-/

namespace RestorableShortestPaths.Schedule.Setup

open Parameters Padding.Flood Private
variable {n m a c C : Nat} [NeZero n]
abbrev Output (n c : Nat) := Fin (layerCount n c) → Nat → Option Binary.Bits

def number (X : Nat) (w : Option Binary.Bits) : Nat :=
  ((w.bind (Label.readID X)).map Fin.val).getD 0

@[simp] theorem number_inject {X p : Nat} (hp : p ≤ X) (z : Fin p) :
    number X (some (inject X hp z)) = z.val := by simp [number,recover]

def readClock (d : Nat) (o : Output n c) (id : Fin m → Fin (modulus n m a c C))
    (j : Fin m) (r : Nat) : Nat :=
  let R := radius n d
  let k := degree n a c
  let X := Alpha n m a c d C
  let last := fun i => number X (o i R)
  let ok := Finset.univ.filter fun i => number X (o i (2*R+k+1+r)) = 1
  let copies := ok.image (fun i => finProdFinEquiv (i,identifier (last i)))
  let seed := fun z : Fin (layerCount n c*n) => fun t : Fin k =>
    let i := (finProdFinEquiv.symm z).1
    (number X (o i (R+1+(last i/n+t.val))) : ZMod (modulus n m a c C))
  r+earliest (h := copiesPer n c) (buckets n a c C) copies (words seed id j)

def physical (A : Ports n) (x : Draw n (degree n a c) (rawWidth n m a c C) c) (d : Nat) :
    BlackBox.Times n m := fun j v r => readClock d (fun i t => layer A i x d v t) (Parameters.id n a c C) j r

theorem last_word (A : Ports n) (x : Draw n (degree n a c) (rawWidth n m a c C) c)
    (d : Nat) (i : Fin (layerCount n c)) (v : Fin n) :
    number (Alpha n m a c d C) (layer A i x d v (radius n d)) =
      labels A (2*d+1) (Padding.Execution.decode x.1 i) v := by
  simp [layer,word,labels,radius,Nat.log2_two_pow]

theorem tested (A : Ports n) (x : Draw n (degree n a c) (rawWidth n m a c C) c)
    (d : Nat) (i : Fin (layerCount n c)) (v : Fin n) (r : Nat) (hr : r ≤ d) :
    number (Alpha n m a c d C) (layer A i x d v (2*radius n d+degree n a c+1+r)) =
      (if Padding.Local.test A (roots A (2*d+1) (Padding.Execution.decode x.1) i) r v then 1 else 0) := by
  let R := radius n d
  let k := degree n a c
  let t := 2*R+k+1+r
  have h₁ : ¬t ≤ R := by dsimp [t];omega
  have h₂ : ¬t < R+1+(R+k) := by dsimp [t];omega
  have h₃ : t < stride n a c d := by unfold stride; change t < 2*R+k+d+2;dsimp [t];omega
  change number _ (layer A i x d v t) = _
  rw [layer,ite_eq_right h₁,ite_eq_right h₂,ite_eq_left h₃,number_inject]
  rw [show t-(2*radius n d+degree n a c+1)=r by dsimp [t,R,k];omega]
  unfold roots
  split <;> rfl

private theorem decodedField {N : Nat} [NeZero N] (z : ZMod N) :
    (((ZMod.finEquiv N).symm z).val : ZMod N) = z := by
  cases N with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ N => exact ZMod.natCast_zmod_val z

theorem coefficient (A : Ports n) {G : Graph (Fin n)} (hA : ∀ v u, u ∈ A v ↔ G.adj v u)
    (x : Draw n (degree n a c) (rawWidth n m a c C) c) (d : Nat) (i : Fin (layerCount n c))
    (v : Fin n) (j : Fin (degree n a c)) :
    let raw := Padding.Execution.decode x.1 i
    let f := formed A (2*d+1) raw
    (number (Alpha n m a c d C) (layer A i x d v (radius n d+1+(f.depth v+j.val))) :
      ZMod (modulus n m a c C)) = seedTape x.2 (finProdFinEquiv (i,f.root v)) j := by
  intro raw f
  rw [(seed_slot A i x d v j).2,arrives (formed_valid hA (2*d+1) raw)]
  simp only [Option.map_some,number_inject]
  exact decodedField (N := modulus n m a c C) _

private theorem restrict {h U N : Nat} [NeZero h] [NeZero N] (Q : Nat) (I : Finset (Fin U))
    (f g : Fin U → Fin N) (he : ∀ z ∈ I, f z = g z) :
    earliest (h := h) Q I f = earliest (h := h) Q I g := by
  unfold earliest
  split
  next hi =>
    have hs : I.image f = I.image g := Finset.image_congr he
    have same {u v : Finset (Fin N)} (hu : u.Nonempty) (hv : v.Nonempty) (e : u=v) :
        u.min' hu=v.min' hv := by subst v;rfl
    rw [same _ _ hs]
  · rfl

set_option maxHeartbeats 700000 in
theorem physical_eq {A : Ports n} {G : Graph (Fin n)} (hA : ∀ v u, u ∈ A v ↔ G.adj v u)
    (x : Draw n (degree n a c) (rawWidth n m a c C) c) (d : Nat)
    (j : Fin m) (v : Fin n) (r : Nat) (hr : r ≤ d) :
    physical (m := m) A x d j v r = launch A (Parameters.id n a c C) d (buckets n a c C) x j v r := by
  let a' := Padding.Execution.decode x.1
  let root := roots A (2*d+1) a'
  let copies := Padding.Local.copies A root v r
  unfold physical readClock launch
  rw [clock_exact hA]
  unfold time
  apply congrArg (r+·)
  simp only [last_word,fun i => tested A x d i v r hr]
  have ok (q : Bool) : ((if q then 1 else 0) : Nat) = 1 ↔ q := by cases q <;> decide
  simp only [ok]
  change earliest (h := copiesPer n c) (N := modulus n m a c C) _ copies _ = earliest (h := copiesPer n c) (N := modulus n m a c C) _ copies _
  apply restrict
  intro z hz
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
  apply congrArg ((ZMod.finEquiv _).symm)
  apply congrArg (fun pol => Seed.draw pol _)
  funext t
  simpa only [root,a',roots,formed,Equiv.symm_apply_apply] using coefficient A hA x d i v t

end RestorableShortestPaths.Schedule.Setup
