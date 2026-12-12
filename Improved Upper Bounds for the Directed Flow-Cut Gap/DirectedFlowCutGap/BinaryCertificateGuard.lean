import DirectedFlowCutGap.RationalUpperFactorCertificate
import DirectedFlowCutGap.BinaryFractionalRows
import DirectedFlowCutGap.RawWeightedMasses

/-! The scalar work in a certificate check on stored binary masses. -/
namespace DirectedFlowCutGap.BinaryCertificateGuard

open scoped BigOperators
open BinaryArithmetic (value)
open BinaryRational (Fraction decode zero one StoredBounded)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryFractionalRows (sum)
open CompactExactCutLaw (Edge rationalWeight)
open FractionalCoverRawCore (rational)
open RationalEdgeThresholds (Weights demands)

def massValue (mass : Fraction) : ℚ := rational (decode mass)

private def natural (n : ℕ) : Fraction := ⟨n.bits,[true],by decide⟩

private theorem natural_value (n : ℕ) : massValue (natural n) = n := by
  have code : decode (natural n) = RawNonnegativeRational.Code.ofNat n := by
    change { num := value n.bits, den := value [true], positive_den := _ } = RawNonnegativeRational.Code.ofNat n
    rw [BinaryArithmetic.value_bits]
    rfl
  simp [massValue,code]

def normalize {s : ℕ} (mass : Fin s → Fraction) : Bool × ℕ :=
  let total := sum (List.ofFn mass)
  let lower := BinaryRational.le one total.1
  let upper := BinaryRational.le total.1 one
  (lower.1 && upper.1,total.2+lower.2+upper.2+8)

private def selected {n s : ℕ} (cut : Fin s → Finset (Edge n)) (mass : Fin s → Fraction)
    (e : Edge n) : List Fraction := List.ofFn (fun i => if e ∈ cut i then mass i else zero)

def marginal {n s : ℕ} (w : Weights n) (factor : ℕ)
    (cut : Fin s → Finset (Edge n)) (mass : Fin s → Fraction) (e : Edge n) : Bool × ℕ :=
  let selectedMass := sum (selected cut mass e)
  let cap := BinaryRational.mul (natural factor) w[e.1.val][e.2.val]
  let compare := BinaryRational.le selectedMass.1 cap.1
  (compare.1,selectedMass.2+cap.2+compare.2+8)

theorem normalize_value {s : ℕ} (mass : Fin s → Fraction) :
    (normalize mass).1 = true ↔ ∑ i, massValue (mass i) = 1 := by
  have total : massValue (sum (List.ofFn mass)).1 = ∑ i, massValue (mass i) := by
    simp [massValue,BinaryFractionalRows.sum_decode,List.map_ofFn,List.sum_ofFn,Function.comp_def]
  have unit : massValue one = 1 := by simpa [natural,one,Nat.one_bits] using natural_value 1
  simp only [normalize,Bool.and_eq_true,BinaryRational.le_decode,FractionalCoverRawCore.code_le_iff]
  change (massValue one ≤ massValue (sum (List.ofFn mass)).1 ∧
    massValue (sum (List.ofFn mass)).1 ≤ massValue one) ↔ _
  rw [total,unit]
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge,h.le⟩⟩

theorem marginal_value {n s : ℕ} (w : Weights n) (factor : ℕ)
    (cut : Fin s → Finset (Edge n)) (mass : Fin s → Fraction) (e : Edge n) :
    (marginal w factor cut mass e).1 = true ↔
      (∑ i, if e ∈ cut i then massValue (mass i) else 0) ≤ factor*rationalWeight w e := by
  have left : massValue (sum (selected cut mass e)).1 =
      ∑ i, if e ∈ cut i then massValue (mass i) else 0 := by
    have none : massValue zero = 0 := by simpa [natural,zero,Nat.zero_bits] using natural_value 0
    simp only [massValue,BinaryFractionalRows.sum_decode,FractionalCoverRawCore.rational_sum,selected,
      List.map_ofFn,List.sum_ofFn,Function.comp_def]
    exact Finset.sum_congr rfl fun i _ => by
      change massValue (if e ∈ cut i then mass i else zero) = _
      split
      · rfl
      · exact none
  have right : massValue (BinaryRational.mul (natural factor) w[e.1.val][e.2.val]).1 =
      factor*rationalWeight w e := by
    simp only [massValue,BinaryRational.mul_decode,FractionalCoverRawCore.rational_mul]
    change massValue (natural factor) * rationalWeight w e = _
    rw [natural_value]
  simp only [marginal,BinaryRational.le_decode,FractionalCoverRawCore.code_le_iff]
  change massValue (sum (selected cut mass e)).1 ≤
    massValue (BinaryRational.mul (natural factor) w[e.1.val][e.2.val]).1 ↔ _
  rw [left,right]

/-- Demand and size checks are the existing original-graph predicates. Charge only scalar arithmetic. -/
def check {n s : ℕ} (A : Adjacency n) (w : Weights n) (factor : ℕ)
    (cut : Fin s → Finset (Edge n)) (mass : Fin s → Fraction) : Bool × ℕ :=
  let initial := normalize mass
  let checked := (RetainedTapeInput.allPairs n).map (marginal w factor cut mass)
  (decide (s ≤ n*n+1 ∧ ∀ i, RationalExactEdgeOracle.checkDemandCut A (demands A w) (cut i) = true) &&
    initial.1 && checked.all Prod.fst,initial.2+(checked.map Prod.snd).sum)

theorem check_value {n s : ℕ} (A : Adjacency n) (w : Weights n) (factor : ℕ)
    (cut : Fin s → Finset (Edge n)) (mass : Fin s → Fraction) :
    (check A w factor cut mass).1 = RationalUpperFactorCertificate.check A w factor cut
      (fun i => massValue (mass i)) := by
  apply Bool.eq_iff_iff.mpr
  have allCaps : ((RetainedTapeInput.allPairs n).map (marginal w factor cut mass)).all Prod.fst = true ↔
      ∀ e, (∑ i, if e ∈ cut i then massValue (mass i) else 0) ≤ factor*rationalWeight w e := by
    rw [List.all_eq_true]
    constructor
    · intro checked e
      exact (marginal_value w factor cut mass e).mp
        (checked _ (List.mem_map.mpr ⟨e,RetainedTapeInput.mem_allPairs e,rfl⟩))
    · intro caps result member
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp member
      exact (marginal_value w factor cut mass e).mpr (caps e)
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,allCaps,normalize_value,
    RationalUpperFactorCertificate.check]
  constructor
  · rintro ⟨⟨⟨size,valid⟩,normal⟩,caps⟩
    exact ⟨size,valid,fun i => FractionalCoverRawCore.rational_nonneg _,normal,caps⟩
  · rintro ⟨size,valid,_,normal,caps⟩
    exact ⟨⟨⟨size,valid⟩,normal⟩,caps⟩

private def normalBudget (s B : ℕ) : ℕ :=
  BinaryFractionalRows.sumBound s B + 2*(2048*(s*(B+1)+2)^2)+8

private def marginBudget (s B : ℕ) : ℕ :=
  BinaryFractionalRows.sumBound s B + 2048*(B+1)^2 +
    2048*(s*(B+1)+2*B+3)^2+8

private theorem sumBounds {s : ℕ} (rows : List Fraction) (B : ℕ) (count : rows.length = s)
    (fields : ∀ a ∈ rows, StoredBounded a B) :
    StoredBounded (sum rows).1 (s*(B+1)+1) ∧ (sum rows).2 ≤ BinaryFractionalRows.sumBound s B := by
  have actual := BinaryFractionalRows.sum_stored_bound rows B
    (fun a h => BinaryFractionalRows.stored_raw_bound (fields a h))
  have paid := BinaryFractionalRows.sum_charge rows B fields
  exact ⟨by rwa [count] at actual,by rwa [count] at paid⟩

private theorem normalize_paid {s : ℕ} (mass : Fin s → Fraction) (B : ℕ)
    (fields : ∀ i, StoredBounded (mass i) B) : (normalize mass).2 ≤ normalBudget s B := by
  let rows := List.ofFn mass
  obtain ⟨width,paid⟩ := sumBounds (s := s) rows B (by simp [rows]) (fun a h => by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    exact fields i)
  have oneWidth : StoredBounded one (s*(B+1)+1) := by simp [StoredBounded,one]
  have leOne := BinaryRational.le_charge width oneWidth
  have oneLe := BinaryRational.le_charge oneWidth width
  unfold normalize normalBudget
  change (sum rows).2+(BinaryRational.le one (sum rows).1).2+
      (BinaryRational.le (sum rows).1 one).2+8 ≤ _
  linarith only [paid,leOne,oneLe]

set_option maxRecDepth 1400 in
private theorem marginal_paid {n s : ℕ} (w : Weights n) (factor : ℕ)
    (cut : Fin s → Finset (Edge n)) (mass : Fin s → Fraction) (e : Edge n) (B : ℕ)
    (positive : 1 ≤ B) (factorFits : factor.bits.length ≤ B)
    (edgeFits : StoredBounded w[e.1.val][e.2.val] B)
    (massesFit : ∀ i, StoredBounded (mass i) B) : (marginal w factor cut mass e).2 ≤ marginBudget s B := by
  let rows := selected cut mass e
  have fields (a : Fraction) (h : a ∈ rows) : StoredBounded a B := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    split
    · exact massesFit i
    · exact ⟨by simp [zero],by simpa [zero] using positive⟩
  obtain ⟨width,paid⟩ := sumBounds (s := s) rows B (by simp [rows,selected]) fields
  have factorWidth : StoredBounded (natural factor) B := ⟨factorFits,by simpa [natural] using positive⟩
  let cap := BinaryRational.mul (natural factor) w[e.1.val][e.2.val]
  have mulPaid : cap.2 ≤ 2048*(B+1)^2 := BinaryRational.mul_charge factorWidth edgeFits
  have capWidth : StoredBounded cap.1 (B+B+1) :=
    BinaryRational.mul_stored_bounded (BinaryFractionalRows.stored_raw_bound factorWidth)
      (BinaryFractionalRows.stored_raw_bound edgeFits)
  let H := s*(B+1)+2*B+2
  have larger : StoredBounded (sum rows).1 H :=
    ⟨width.1.trans (by dsimp [H]; omega),width.2.trans (by dsimp [H]; omega)⟩
  have capLarger : StoredBounded cap.1 H :=
    ⟨capWidth.1.trans (by dsimp [H]; omega),capWidth.2.trans (by dsimp [H]; omega)⟩
  have compare := BinaryRational.le_charge larger capLarger
  unfold marginal marginBudget
  change (sum rows).2+cap.2+(BinaryRational.le (sum rows).1 cap.1).2+8 ≤ _
  have arithmetic : H+1 = s*(B+1)+2*B+3 := by unfold H; omega
  rw [arithmetic] at compare
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add paid mulPaid) compare) 8

def scalarBudget (n s B : ℕ) : ℕ := normalBudget s B + n*n*marginBudget s B

theorem check_scalar_paid {n s : ℕ} (A : Adjacency n) (w : Weights n) (factor : ℕ)
    (cut : Fin s → Finset (Edge n)) (mass : Fin s → Fraction) (B : ℕ)
    (positive : 1 ≤ B) (factorFits : factor.bits.length ≤ B)
    (edgesFit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] B)
    (massesFit : ∀ i, StoredBounded (mass i) B) :
    (check A w factor cut mass).2 ≤ scalarBudget n s B := by
  let checked := (RetainedTapeInput.allPairs n).map (marginal w factor cut mass)
  have each (r : Bool × ℕ) (member : r ∈ checked) : r.2 ≤ marginBudget s B := by
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp member
    exact marginal_paid w factor cut mass e B positive factorFits (edgesFit e) massesFit
  have total := RawWeightedMasses.total_le_length_mul checked (marginBudget s B) each
  have count : checked.length = n*n := by simp [checked,RetainedTapeInput.allPairs]
  change (checked.map Prod.snd).sum ≤ _ at total
  rw [count] at total
  exact Nat.add_le_add (normalize_paid mass B massesFit) total

end DirectedFlowCutGap.BinaryCertificateGuard
