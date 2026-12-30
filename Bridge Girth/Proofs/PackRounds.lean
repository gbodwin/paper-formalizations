import PackDrift
set_option autoImplicit false
namespace Bridge.Clean.Hop.Packing
open Dye Core
variable {P V X : Type} {s t : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p H k L B T h d M : Nat}

abbrev Palette (P : Type) := P → Prop

def enlarge (ps : List P) (A : Palette P) (f : P → Nat) : Palette P := fun r => A r ∨ (r ∈ ps ∧ f r=0)

noncomputable def trial (ps : List P) (d : Nat) (F : Palette P → Nat) :
    Nat → Palette P → Nat
  | 0, a => F a
  | i+1, a => sumD d ps (fun f => trial ps d F i (enlarge ps a f))

theorem trialBound {F : Palette P → Nat} (b : ∀ a, F a ≤ 1) (i : Nat) (a : Palette P) :
    trial ps d F i a ≤ (d^ps.length)^i := by
  induction i generalizing a with
  | zero => simpa [trial] using b a
  | succ i ih =>
    rw [trial,Nat.pow_succ',← sConst]
    exact sMon _ _ (fun _ => ih _)

structure Arm (ps : List P) (d h T L : Nat) (vol : Nat → Palette P → Nat) : Prop where
  cap : T ≤ 2^h
  pos : ∀ i a, 0 < vol i a
  up : ∀ i a f, vol (i+1) a ≤ vol i (enlarge ps a f)
  grow : ∀ i, i < L → ∀ a, 2*vol (i+1) a ≤ T →
    Frontier ps d h (vol (i+1) a) (fun f => vol i (enlarge ps a f))

variable {vol : Nat → Palette P → Nat}

noncomputable def failed (vol : Nat → Palette P → Nat) (T : Nat) (a : Palette P) :=
  flag (2*vol 0 a ≤ T)

theorem stuck (b : Arm ps d h T L vol) (i : Nat) (a : Palette P)
    (done : T < 2*vol i a) : trial ps d (failed vol T) i a = 0 := by
  induction i generalizing a with
  | zero => simp [trial,failed,flag,Nat.not_le.mpr done]
  | succ i ih =>
    have z : (fun f => trial ps d (failed vol T) i (enlarge ps a f)) = fun _ => 0 :=
      funext (fun f => ih _ (by have := b.up i a f; omega))
    rw [trial,z,sConst,Nat.mul_zero]

def limit (h : Nat) := 512*h*((h+1)*2^h)

theorem duration (b : Arm ps d h T L vol) (i : Nat) (le : i≤L) (a : Palette P) :
    (d^ps.length)^i * Capital h (vol i a) + i*2^h*trial ps d (failed vol T) i a ≤
      (d^ps.length)^i * limit h := by
  have top : Capital h (vol i a) ≤ limit h := Nat.mul_le_mul_left _ (ceilingW _ _)
  induction i generalizing a with
  | zero => simpa using top
  | succ i ih =>
    by_cases done : T < 2*vol (i+1) a
    · rw [stuck b _ _ done,Nat.mul_zero,Nat.add_zero]
      exact Nat.mul_le_mul_left _ top
    have l := drift (b.grow i le a (by omega)) (b.pos _ _) (by have := b.cap;omega) (b.up i a)
    have t := sMon d ps (fun f => ih (by omega) (enlarge ps a f)
      (Nat.mul_le_mul_left _ (ceilingW _ _)))
    rw [sumAdd,sScale,sScale,sConst] at t
    have d' := Nat.mul_le_mul_left ((d^ps.length)^i) l
    rw [← Nat.mul_assoc,Nat.mul_add] at d'
    have y := Nat.mul_le_mul_left (2^h) (trialBound (ps:=ps) (d:=d) (F:=failed vol T)
      (by intro x; unfold failed flag; split <;> decide) (i+1) a)
    rw [Nat.pow_succ,trial,Nat.mul_comm (2^h) ((d^ps.length)^i*d^ps.length)] at y
    rw [← Nat.mul_assoc (d^ps.length) _ (limit h),Nat.mul_comm (d^ps.length) ((d^ps.length)^i)] at t
    rw [Nat.pow_succ,trial,Nat.succ_mul i,Nat.add_mul]
    omega

end Bridge.Clean.Hop.Packing
