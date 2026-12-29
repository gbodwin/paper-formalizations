import TrialTau
import TrialDirect
import TrialCharge
import CompactChoice
namespace GraphRegularity.Gate.Trial
open Machine Addr Cost LearnRun
variable {α : Type} {n κ k r U s : ℕ} {A : MatrixQ n} {q : OracleQ n} {o : Weak.Port α}
variable {x : DistQ n} {τ : ℚ}
abbrev Input := ℕ × ℕ × Store × Store
def expand : Box Input Base where
  S := Compact.PairState Base
  start := fun (n,w,h,m) => Compact.pair Base n w h m
  step := Compact.next (fun n h m => (n,h,m)) (fun _ => none)
  out
    | .run v => some v
    | _ => none
def input (w j : ℕ) (τ : ℚ) (A : MatrixQ n) : Input :=
  (n,w,Compact.pack (Orbit.fields n j τ),Compact.pack (Compact.matrix A))
theorem expandT (ha : WL.Sized k A) (ht : Bits k (τ:ℝ)) (κ : ℕ) :
    let w := wd n k κ
    expand.Runs (Compact.charge n 5 w) (input w (8*κ) τ A) (base w (8*κ) τ A) := by
  intro w
  let K := Expr.width (adjOps n) (bits n k κ)
  have l : bits n k κ ≤ K := Nat.le_add_left _ _
  have m := (roomK n k κ).trans l
  have g : ∀ x ∈ Orbit.fields n (8*κ) τ, Fits (K+1) (rep x) := by
    apply Compact.fit01
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · exact fits_bits (WL.natBit ((hasRoom n k κ).trans l))
    · exact fits_bits (WL.natBit ((roomJ n k κ).trans l))
    · exact fits_bits (ht.mono m)
  have u := Compact.prepare (fun n h m => (n,h,m)) (fun _ => none) _ A g (Compact.matrix_fit A ha m)
  exact ⟨_,u,rfl,rfl⟩
def compact (o : Weak.Port α) := expand ▷▷ program o
def localTime (n k κ : ℕ) := Box.join (Compact.charge n 5 (wd n k κ)) (time n k κ 0)
theorem compactT [NeZero n] (ho : port o q k κ U) (ha : WL.Sized k A) (ht : Bits k (τ:ℝ)) :
    let w := wd n k κ
    let j := 8*κ
    (compact o).Runs (localTime n k κ + calls n * U) (input w j τ A)
      (win w j τ A (fullWord q κ U ha ht).1) := by
  intro w j
  have h := (expandT ha ht κ).seqT (programT ho ha ht)
  rw [bill] at h
  exact h.mono (by unfold Box.join localTime;unfold Box.join;omega)
end GraphRegularity.Gate.Trial
