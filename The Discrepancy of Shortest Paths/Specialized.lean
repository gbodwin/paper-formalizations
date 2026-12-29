import PathDiscrepancy
import ExactGrid

/- Preserve all source hypotheses and conclusions except the now proved grid premise. -/

namespace PathDiscrepancy.Grid
open Finset Ordered Grid PathDiscrepancy.Grid.Dyadic
universe u
variable {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

-- CP15 ArcRMS.lean line 10
theorem both_directed_rms_grid (ext : RMS.LarsenSpectral.{0,0,_} R) (m : ℕ) :
    ∃ k ≥ 32, ArcExample R m k (enlargement k) True ∧
      ArcExample R m k 1 False :=
  both_directed_rms ext (PathDiscrepancy.Grid.Dyadic.Net.sampling R) m

end PathDiscrepancy.Grid

namespace PathDiscrepancy.Directed
open Finset Ordered Grid PathDiscrepancy.Grid.Dyadic
universe u

-- CP15 ArcSigns.lean line 26
theorem ordinary_directed_grid {L : Type u} [Field L] [LinearOrder L] [IsStrictOrderedRing L]
    (ext : RMS.LarsenSpectral.{0,0,_} L) (m : ℕ) :
    ∃ (Z : Type u) (f : Fintype Z) (d : DecidableEq Z) (k : ℕ),
      letI := f
      letI := d
      m ≤ Fintype.card Z ∧ 512 ≤ k ∧ 2^k ≤ Fintype.card Z ∧ AllSigns L Z (512*rmsLoss k) :=
  ordinary_directed ext (PathDiscrepancy.Grid.Dyadic.Net.sampling L) m

end PathDiscrepancy.Directed

namespace PathDiscrepancy.Grid
open Finset Ordered Grid PathDiscrepancy.Grid.Dyadic
universe u
variable {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

-- CP15 BothRMS.lean line 10
theorem both_rms_grid (ext : RMS.LarsenSpectral.{0,0,_} R) (m : ℕ) :
    ∃ k ≥ 32, SplitExample R m k (enlargement k) True ∧
      SplitExample R m k 1 False :=
  both_rms ext (PathDiscrepancy.Grid.Dyadic.Net.sampling R) m

end PathDiscrepancy.Grid

namespace PathDiscrepancy.Shortcuts
open Finset Ordered Grid PathDiscrepancy.Grid.Dyadic
universe u
variable {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

-- CP15 OrdinaryBound.lean line 13
theorem appendix_b_grid (trace : LarsenTrace.{0,0}) (m : ℕ) :
    ∃ (V : Type u) (f : Fintype V) (d : DecidableEq V) (b : ℕ),
      letI := f
      letI := d
      m ≤ Fintype.card V ∧ 1 ≤ b ∧ 2^b ≤ Fintype.card V ∧
      Ordinary R V (Fintype.card V) (2^78*b^2) :=
  appendix_b trace (PathDiscrepancy.Grid.Dyadic.Net.sampling R) m

end PathDiscrepancy.Shortcuts

namespace PathDiscrepancy.Leaves
open Finset Ordered Grid PathDiscrepancy.Grid.Dyadic Shortcuts
universe u

-- CP15 OrdinaryRMS.lean line 56
theorem all_pairs_ordinary_grid {L : Type u} [Field L] [LinearOrder L] [IsStrictOrderedRing L]
    (ext : RMS.LarsenSpectral.{0,0,_} L) (m : ℕ) :
    ∃ (V : Type u) (f : Fintype V) (d : DecidableEq V) (k : ℕ),
      letI := f
      letI := d
      m ≤ Fintype.card V ∧ 512 ≤ k ∧ 2^k ≤ Fintype.card V ∧ AllSigns L V (512*rmsLoss k) :=
  all_pairs_ordinary ext (PathDiscrepancy.Grid.Dyadic.Net.sampling L) m

end PathDiscrepancy.Leaves

namespace PathDiscrepancy.Grid
open Finset Ordered Grid PathDiscrepancy.Grid.Dyadic
universe u
variable {R : Type u} [Field R] [LinearOrder R]

-- CP15 PlanarTables.lean line 45
theorem planar_all_pairs_grid [IsStrictOrderedRing R] (trace : LarsenTrace.{0,0})
    (n : ℕ) : AllPairs R n :=
  planar_all_pairs trace (PathDiscrepancy.Grid.Dyadic.Net.sampling R) n

end PathDiscrepancy.Grid

namespace PathDiscrepancy.Grid
open Finset Ordered Grid PathDiscrepancy.Grid.Dyadic
universe u
variable {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {Ω : Type*}

-- CP15 PrivacyGrid.lean line 74
theorem privacy_family_grid (ext : LarsenTrace.{0,0}) (n : ℕ) :
    ∃ (C : Finset R) (K : Finset (Site C)) (g : ℕ),
      n ≤ K.card ∧ 1 ≤ g ∧ 2^(g-1) ≤ K.card ∧
      Obstruction (Ω := Ω) R (index K) K.card (2^68*g^2) :=
  privacy_family ext (PathDiscrepancy.Grid.Dyadic.Net.sampling R) n

end PathDiscrepancy.Grid

namespace PathDiscrepancy.Grid
open Finset Ordered Grid PathDiscrepancy.Grid.Dyadic Reconstruction
universe u
variable {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {Ω : Type*}

-- CP15 PrivateFamily.lean line 12
theorem private_family_grid (trace : LarsenTrace.{0,0})
    (E : Events Ω) (s : R) (k : ℕ) (pos : 0 < k) (prob : s ≤ 1)
    (scale : 6 ≤ (k:R)*s) (m : ℕ) :
    ∃ (C : Finset R) (K : Finset (Site C)) (j d : ℕ),
      let N := Fintype.card (K × Bool)
      m ≤ N ∧ 2^j ≤ N ∧ N < 2^(j+1) ∧ k ≤ d ∧
      N ≤ 2^73*j^6*k^4*d^4 ∧
      ∀ a δ : R, 1 < a → a ≤ 2 → 0 < δ → (k:R)*δ ≤ 1 →
        PrivateLower E (index K) a δ s d :=
  private_family trace (PathDiscrepancy.Grid.Dyadic.Net.sampling R) E s k pos prob scale m

end PathDiscrepancy.Grid

namespace PathDiscrepancy.Grid
open Finset Ordered Grid PathDiscrepancy.Grid.Dyadic Reconstruction
universe u
variable {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {Ω : Type*}

-- CP15 PrivateFamily.lean line 47
theorem private_constants_grid (trace : LarsenTrace.{0,0})
    (E : Events Ω) (m : ℕ) :
    ∃ (C : Finset R) (K : Finset (Site C)) (j d : ℕ),
      let N := Fintype.card (K × Bool)
      m ≤ N ∧ 2^j ≤ N ∧ N < 2^(j+1) ∧ 9 ≤ d ∧
      N ≤ 2^73*j^6*9^4*d^4 ∧ PrivateLower E (index K) (2:R) (1/9) (2/3) d :=
  private_constants trace (PathDiscrepancy.Grid.Dyadic.Net.sampling R) E m

end PathDiscrepancy.Grid

namespace PathDiscrepancy.Grid
open Finset Ordered Grid PathDiscrepancy.Grid.Dyadic
universe u
variable {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

-- CP15 Raw.lean line 77
theorem raw_family_grid (ext : LarsenTrace.{0,0}) (n : ℕ) :
    ∃ (C : Finset R) (K : Finset (Site C)) (G : Finset (K × K)) (l : K → ℕ) (g : ℕ),
      n ≤ K.card ∧ 1 ≤ g ∧ 2^(g-1) ≤ K.card ∧
      BaseTable R G l K.card (2^68*g^2) ∧ SplitTable R G l (2*K.card) (2*(2^68*g^2)) :=
  raw_family ext (PathDiscrepancy.Grid.Dyadic.Net.sampling R) n

end PathDiscrepancy.Grid

namespace PathDiscrepancy.Grid.Dyadic
open Finset Ordered Grid PathDiscrepancy.Grid.Dyadic
universe u
variable {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

-- CP15 SixTen.lean line 15
theorem six_ten_grid (m : ℕ) :
    ∃ k b : ℕ, m ≤ total k ∧ total k = 2^b ∧ Nonempty (Induced R k b) :=
  six_ten (PathDiscrepancy.Grid.Dyadic.Net.dyadic R) m

end PathDiscrepancy.Grid.Dyadic

namespace PathDiscrepancy.Grid.Dyadic
open Finset Ordered Grid PathDiscrepancy.Grid.Dyadic
universe u
variable {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

-- CP15 SixTen.lean line 29
theorem six_ten_floor_grid (m : ℕ) :
    ∃ k b : ℕ, m ≤ total k ∧ 2^b ≤ total k ∧ total k < 2^(b+1) ∧
    Nonempty (Induced R k b) :=
  six_ten_floor (PathDiscrepancy.Grid.Dyadic.Net.sampling R) m

end PathDiscrepancy.Grid.Dyadic

namespace PathDiscrepancy.Grid
open Finset Ordered Grid PathDiscrepancy.Grid.Dyadic
universe u
variable {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

-- CP15 TableRMS.lean line 65
theorem full_rms_family_grid (ext : RMS.LarsenSpectral.{0,0,_} R) (m : ℕ) :
    ∃ (C : Finset R) (K : Finset (Site C)) (a : K → K → Prop)
      (w : K → K → R) (T : K → K → List K) (k : ℕ),
      m ≤ K.card ∧ 32 ≤ k ∧ 2^k ≤ K.card ∧ Shortcuts.System a w T ∧
      RMS.Lower (univ : Finset (K × K)) univ (fun e => (T e.1 e.2).toFinset) K.card (rmsLoss k) :=
  full_rms_family ext (PathDiscrepancy.Grid.Dyadic.Net.sampling R) m

end PathDiscrepancy.Grid

namespace PathDiscrepancy.Extrema
open Finset Ordered Grid PathDiscrepancy.Grid.Dyadic
universe u
variable {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

-- CP15 ThreeClasses.lean line 34
theorem three_classes_grid (tail : SignTail.{u}) (ext : LarsenTrace.{0,0})
    (n : ℕ) :
    ∃ (C : Finset R) (K : Finset (Site C)) (g : ℕ),
      n ≤ Fintype.card (K × Bool) ∧ 1 ≤ g ∧ 2^(g-1) ≤ Fintype.card (K × Bool) ∧
      let D := 2*coefficient 1048576 2 g
      benchmark R (fun _ : (K × Bool) → (K × Bool) → Prop => True) D ∧
      benchmark R (bip (V := K × Bool)) D ∧
      benchmark R (planeGraphs (V := K × Bool) R) D :=
  three_classes tail ext (PathDiscrepancy.Grid.Dyadic.Net.sampling R) n

end PathDiscrepancy.Extrema

namespace PathDiscrepancy.Grid
open Finset Ordered Grid PathDiscrepancy.Grid.Dyadic
universe u
variable {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {Ω : Type*}

-- CP15 PrivacyAtOne.lean line 280
theorem privacy_familyThree_grid (ext : LarsenTrace.{0,0}) (n : ℕ) :
    ∃ (C : Finset R) (K : Finset (Site C)) (g : ℕ),
      n ≤ K.card ∧ 1 ≤ g ∧ 2^(g-1) ≤ K.card ∧
      ObstructionThree (Ω := Ω) R (index K) K.card (2^68*g^2) :=
  privacy_familyThree ext (PathDiscrepancy.Grid.Dyadic.Net.sampling R) n

end PathDiscrepancy.Grid

namespace PathDiscrepancy.Grid
open Finset Ordered Grid PathDiscrepancy.Grid.Dyadic Reconstruction
universe u
variable {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {Ω : Type*}

-- CP15 PrivacyAtOne.lean line 298
theorem private_familyThree_grid (trace : LarsenTrace.{0,0})
    (E : Events Ω) (s : R) (k : ℕ) (pos : 0 < k) (prob : s ≤ 1)
    (scale : 8 ≤ (k:R)*s) (m : ℕ) :
    ∃ (C : Finset R) (K : Finset (Site C)) (j d : ℕ),
      let N := Fintype.card (K × Bool)
      m ≤ N ∧ 2^j ≤ N ∧ N < 2^(j+1) ∧ k ≤ d ∧
      N ≤ 2^73*j^6*k^4*d^4 ∧
      ∀ a δ : R, 1 < a → a ≤ 3 → 0 < δ → (k:R)*δ ≤ 1 →
        PrivateLower E (index K) a δ s d :=
  private_familyThree trace (PathDiscrepancy.Grid.Dyadic.Net.sampling R) E s k pos prob scale m

end PathDiscrepancy.Grid

namespace PathDiscrepancy.Grid
open Finset Ordered Grid PathDiscrepancy.Grid.Dyadic Reconstruction
universe u
variable {Ω : Type*}

-- CP15 PrivacyAtOne.lean line 334
theorem privacy_at_one_grid (trace : LarsenTrace.{0,0})
    (E : Events Ω) (m : ℕ) :
    ∃ (C : Finset ℝ) (K : Finset (Site C)) (j d : ℕ),
      let N := Fintype.card (K × Bool)
      m ≤ N ∧ 2^j ≤ N ∧ N < 2^(j+1) ∧ 12 ≤ d ∧
      N ≤ 2^73*j^6*12^4*d^4 ∧
      PrivateLower E (index K) (Real.exp 1) (1/(N:ℝ)) (2/3) d :=
  privacy_at_one trace (PathDiscrepancy.Grid.Dyadic.Net.sampling ℝ) E m

end PathDiscrepancy.Grid
