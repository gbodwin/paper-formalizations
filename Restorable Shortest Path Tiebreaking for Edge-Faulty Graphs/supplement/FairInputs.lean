import RestorableShortestPaths.Sampler
import RestorableShortestPaths.PortConclusion
namespace FairInputs
open RestorableShortestPaths Randomized Distributed Local Truncated Additive
variable {n m c σ b r : Nat} {X Y : Type} [Fintype X] [Fintype Y]
abbrev BitsAt (m b : Nat) := Fin m → Fin b → Bool

def read (w : BitsAt m b) : Fin m → Fin (2^b) := fun i => sampleIndex (w i)

theorem private_read {u v : BitsAt m b} (i : Fin m) (h : u i = v i) : read u i = read v i :=
  congrArg sampleIndex h

noncomputable def table (m b : Nat) : BitsAt m b ≃ (Fin m → Fin (2^b)) :=
  Equiv.arrowCongr (Equiv.refl (Fin m)) (Equiv.ofBijective _ (sample_bijective b))

abbrev RootBits (n c r : Nat) := BitsAt n ((r*roundsLog n c).log2+1)
abbrev DelayWords (n c σ r : Nat) := BitsAt (addresses₁ n) (delayBits σ (target n c r))
abbrev Pair (n c σ r : Nat) := RootBits n c r × DelayWords n c σ r
abbrev Private₂ (n m c σ : Nat) := BitsAt m (drawSize n (c+5)) × Pair n c σ (root n σ 2)
abbrev Private₃ (n m c σ : Nat) := BitsAt m (drawSize n (c+5)) ×
  RootBits n c ((root n σ 8)^2) × Pair n c (middle n σ (root n σ 8)) (root n σ 8)
abbrev Select (n b : Nat) := BitsAt n (((scale n b)^b*1).log2+1)

def decode₂ (w : Private₂ n m c σ) : Tape₂ n m c σ := (read w.1,read w.2.1,read w.2.2)
def decode₃ (w : Private₃ n m c σ) : Tape₃ n m c σ :=
  (read w.1,read w.2.1,read w.2.2.1,read w.2.2.2)

theorem bij₂ : Function.Bijective (@decode₂ n m c σ) :=
  ((table m (drawSize n (c+5))).prodCongr
    ((table n ((root n σ 2*roundsLog n c).log2+1)).prodCongr
    (table (addresses₁ n) (delayBits σ (target n c (root n σ 2)))))).bijective

theorem bij₃ : Function.Bijective (@decode₃ n m c σ) :=
  let r := root n σ 8
  ((table m (drawSize n (c+5))).prodCongr ((table n ((r^2*roundsLog n c).log2+1)).prodCongr
    ((table n ((r*roundsLog n c).log2+1)).prodCongr
    (table (addresses₁ n) (delayBits (middle n σ r) (target n c r)))))).bijective

theorem pull {E : Y → Prop} (g : X → Y) (h : Function.Bijective g) :
    Usually n c (fun x => E (g x)) ↔ Usually n c E := by
  classical
  let e := Equiv.ofBijective g h
  let f := Equiv.subtypeEquiv (p := fun x => ¬ E (g x)) (q := fun y => ¬ E y) e (fun _ => Iff.rfl)
  unfold Usually
  rw [← Fintype.card_subtype,← Fintype.card_subtype,Fintype.card_congr f,Fintype.card_congr e]

theorem mean (g : X → Y) (h : Function.Bijective g) (f K : Nat) (H : Y → Graph (Fin n)) :
    Expected b c f K (fun x => H (g x)) ↔ Expected b c f K H := by
  let e := Equiv.ofBijective g h
  have he : (∑ x, (edges (H (g x))).card) = ∑ y, (edges (H y)).card :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  unfold Expected
  rw [he,Fintype.card_congr e]

abbrev Public₂ (n m c : Nat) := Select n 2 × Private₂ n m (c+2) (quota n 2 c)
abbrev Public₃ (n m c : Nat) := Select n 8 × Private₃ n m (c+2) (quota n 8 c)
def choose₂ (w : Public₂ n m c) : Coin n 2 × Random₂ n m c := (read w.1,decode₂ w.2)
def choose₃ (w : Public₃ n m c) : Coin n 8 × Random₃ n m c := (read w.1,decode₃ w.2)
theorem select₂ : Function.Bijective (@choose₂ n m c) :=
  ((table n (((Additive.scale n 2)^(2:Nat)*(1:Nat)).log2+1)).prodCongr
    (Equiv.ofBijective _ (@bij₂ n m (c+2) (quota n 2 c)))).bijective
theorem select₃ : Function.Bijective (@choose₃ n m c) :=
  ((table n (((Additive.scale n 8)^(8:Nat)*(1:Nat)).log2+1)).prodCongr
    (Equiv.ofBijective _ (@bij₃ n m (c+2) (quota n 8 c)))).bijective
#print axioms bij₂
#print axioms bij₃
#print axioms select₂
#print axioms select₃
#print axioms pull
#print axioms mean
end FairInputs
