import PartialEFT.Height

namespace PartialEFT.Suzuki.Wilson
open scoped Pointwise

/-- The unverified global input is a pair of stabilizer factorizations,
generation by the two stabilizers, and the two sparse involutions. -/
structure Data (K G : Type) [Field K] [Group G] [MulAction G (Space K)] where
  s : Bool → G
  sq : ∀ b, s b * s b = 1
  mirror_support : ∀ b, Sparse K (s b) (reflEntry b)
  fixed : ∀ b, s b • origin K b = origin K b
  generate : ∀ g : G, ProductOf (origin K) g
  factor : ∀ b (g : G), g • origin K b = origin K b →
    g • origin K (!b) = origin K (!b) ∨
      ∃ u : G, Positive K b u ∧ g • origin K (!b) = u • s b • origin K (!b)

namespace Data
variable {K G : Type} [Field K] [Group G] [MulAction G (Space K)] (D : Data K G)

/-- Alternating word from the initial line, with the empty word used twice. -/
def word : ℕ → G
  | 0 => 1
  | 1 => 1
  | i+2 => word (i+1) * D.s (oddSide (i+1))

theorem back (i : ℕ) :
    D.word i • origin K (!oddSide i) =
      let j := if i=0 then 1 else i-1
      D.word j • origin K (oddSide j) := by
  match i with
  | 0 => rfl
  | 1 => rfl
  | i+2 =>
    dsimp only
    rw [ite_eq_right (by omega : i+2 ≠ 0),show i+2-1 = i+1 by omega,word,
      otherSide (i+1),Bool.not_not,mul_smul,D.fixed]

theorem forward (i : ℕ) (pos : 0 < i) :
    D.word i • D.s (oddSide i) • origin K (!oddSide i) =
      D.word (i+1) • origin K (oddSide (i+1)) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  conv => rhs; rw [word,mul_smul,otherSide (j+1)]

theorem track (i : ℕ) (hi : i ≤ 8) : Tracks K (D.word i) 0 i := by
  induction i with
  | zero => intro d z; rw [word,one_smul]
  | succ i ih =>
    cases i with
    | zero =>
      intro d z
      rw [word,one_smul]
      rfl
    | succ i =>
      rw [word]
      have a := reflTrack (i := i+1) (by omega) (D.sq _) (D.mirror_support _)
      rw [show after (i+1) = i+2 by unfold after; split <;> omega] at a
      exact (ih (by omega)).mul a

theorem rank (i : ℕ) (hi : i ≤ 8) :
    height 0 (oddSide i) (D.word i • origin K (oddSide i)) = i := by
  rw [height_move (D.track i hi),base_height]
  exact path_table ⟨i,by omega⟩

variable [Finite K]
noncomputable def apartment : Apartment G (Set (Space K)) where
  o := origin K
  s := D.s
  U b := {g | Positive K b g}
  P := parabolic K G
  h := height 0
  v i := D.word i • origin K (oddSide i)
  w := D.word
  gen := D.generate
  split := D.factor
  fix := D.fixed
  start := by change (1:G) • origin K false = _; rw [one_smul]
  middle _ _ := rfl
  back i _ := D.back i
  forward i hi _ := D.forward i hi
  rank := D.rank
  stable _ h := height_move h
  root _ h := root_fixed h
  triangular i hi _ hu := ((D.track i hi).mul (positiveTrack hi hu)).mul (D.track i hi).inv
  ends i hi := by
    have a : i ≤ 8 := by omega
    have h := reflTrack a (D.sq _) (D.mirror_support _)
    rw [show after i = i by unfold after; rw [ite_eq_left hi]] at h
    exact ((D.track i a).mul h).mul (D.track i a).inv

include D in
theorem girth : (flags G (axes K 2) (axes K 1)).Girth16 := D.apartment.girth

end Data
open Incidence

theorem compatible {i : ℕ} {H : Candidate i} (D : Data (Binary i) H)
    (c : Chart (model i H) (twist i)) : Compatible i H :=
  ⟨c,⟨D.apartment.gradingAt _⟩⟩

theorem geometry (h : ∀ i, ∃ H : Candidate i,
    Nonempty (Data (Binary i) H) ∧ Nonempty (Chart (model i H) (twist i))) : Geometry := by
  apply from_orbits
  intro i
  obtain ⟨H,⟨D⟩,⟨c⟩⟩ := h i
  exact ⟨H,compatible D c⟩

end PartialEFT.Suzuki.Wilson
