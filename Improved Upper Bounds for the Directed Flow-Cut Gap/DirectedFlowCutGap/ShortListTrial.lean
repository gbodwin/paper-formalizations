import DirectedFlowCutGap.ShortListPlay

/-! Test a whole vector of marginal targets without enumerating lists.
Success supplies a checked list. Failure excludes every list of at most
T entries satisfying the unrelaxed bounds, provided T covers n. -/
namespace DirectedFlowCutGap.ShortListTrial

open scoped BigOperators NNRat
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights demands)
open RationalEdgeDecomposition (Good)
open RationalExactEdgeOracle (Edge checkDemandCut checkDemandCut_original_iff selectAvoiding_minimum
  selectAvoidingWithWork_value)
open RationalClippedThresholdDistance (thresholdDemands_eq)
open SupportPriceOracle (oracle)
open ShortListPrices (freq Witness)
open ShortListPlay (Allowed play play_spec rounds)

variable {n : ℕ}

def ban (x : Edge n → ℚ≥0) (T : ℕ) :=
  Finset.univ.filter fun e => x e < (T : ℚ≥0)⁻¹

theorem apart (x : Edge n → ℚ≥0) (T : ℕ) (X : Finset (Edge n)) :
    Disjoint X (ban x T) ↔ ∀ e ∈ X, (T : ℚ≥0)⁻¹ ≤ x e := by
  simp [Finset.disjoint_left,ban]

theorem best (A : Adjacency n) (w : Weights n) (x : Edge n → ℚ≥0) (T : ℕ)
    (c : Edge n → ℚ≥0) (Y : Finset (Edge n)) (valid : Allowed (Good A w) x T Y) :
    let X := oracle A (demands A w) (ban x T) c
    Allowed (Good A w) x T X ∧ (∑ e ∈ X,c e) ≤ ∑ e ∈ Y,c e := by
  obtain ⟨X,found,edges,cut,disjoint,fee⟩ :=
    selectAvoiding_minimum A (demands A w) (ban x T) c valid.1.1 valid.1.2 ((apart x T Y).mpr valid.2)
  simp only [oracle,selectAvoidingWithWork_value,found,Option.getD_some]
  exact ⟨⟨⟨edges,cut⟩,(apart x T X).mp disjoint⟩,fee⟩

def passes (A : Adjacency n) (D : List (Edge n)) (x : Edge n → ℚ≥0)
    (L : List (Finset (Edge n))) : Bool :=
  L.all (checkDemandCut A D) && decide (∀ e : Edge n,
    (L.countP (fun X => decide (e ∈ X)) : ℚ≥0)/(L.length : ℚ≥0) ≤ 4*x e)

theorem passes_iff (A : Adjacency n) (w : Weights n) (x : Edge n → ℚ≥0)
    (L : List (Finset (Edge n))) :
    passes A (demands A w) x L = true ↔
    (∀ X ∈ L, Good A w X) ∧ ∀ e, freq L e ≤ 4*(x e : ℝ) := by
  simp only [passes,Bool.and_eq_true,List.all_eq_true,checkDemandCut_original_iff,decide_eq_true_eq]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro e
  rw [← NNRat.cast_le (K:=ℝ),NNRat.cast_div,NNRat.cast_natCast,NNRat.cast_natCast,
    NNRat.cast_mul,NNRat.cast_ofNat]
  rfl

def trial (A : Adjacency n) (D : List (Edge n)) (x : Edge n → ℚ≥0) (T : ℕ) :
    Option (List (Finset (Edge n))) :=
  let L := play x T (oracle A D (ban x T))
  if passes A D x L then some L else none

def run (A : Adjacency n) (w : Weights n) (x : Edge n → ℚ≥0) (T : ℕ) :=
  trial A (RationalClippedThresholdDistance.thresholdDemands A w) x T

theorem sound {A : Adjacency n} {w : Weights n} {x : Edge n → ℚ≥0} {T : ℕ}
    {L : List (Finset (Edge n))} (hit : run A w x T = some L) :
    0 < L.length ∧ L.length = rounds T ∧
      (∀ X ∈ L, Good A w X) ∧ ∀ e, freq L e ≤ 4*(x e : ℝ) := by
  rw [run,thresholdDemands_eq,trial] at hit
  split at hit
  · rename_i ok
    cases hit
    rw [ShortListPlay.length]
    exact ⟨RationalWeakFamily.edgeRounds_pos ..,rfl,(passes_iff A w x _).mp ok⟩
  · contradiction

theorem complete {A : Adjacency n} {w : Weights n} {x : Edge n → ℚ≥0} {T : ℕ}
    {R : List (Finset (Edge n))} (size : n ≤ T) (h : Witness (Good A w) x T R) :
    ∃ L, run A w x T = some L := by
  have card : Fintype.card (Edge n) ≤ T*T := by
    simpa only [Edge,Fintype.card_prod,Fintype.card_fin] using Nat.mul_le_mul size size
  obtain ⟨valid,bound⟩ := play_spec h card _ (best A w x T)
  have ok := (passes_iff A w x _).mpr ⟨fun X listed => (valid X listed).1,bound⟩
  rw [run,thresholdDemands_eq,trial]
  exact ⟨_,ite_eq_left ok⟩

theorem excludes {A : Adjacency n} {w : Weights n} {x : Edge n → ℚ≥0} {T : ℕ}
    (size : n ≤ T) (miss : run A w x T = none) :
    ¬ ∃ R, Witness (Good A w) x T R := by
  rintro ⟨R,h⟩
  obtain ⟨L,hit⟩ := complete size h
  rw [miss] at hit
  contradiction

end DirectedFlowCutGap.ShortListTrial
