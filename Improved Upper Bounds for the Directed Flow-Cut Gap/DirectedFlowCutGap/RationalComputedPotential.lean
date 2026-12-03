import DirectedFlowCutGap.ComputedPotential

/-! Clear the input denominators and recover a potential when the original
arc lengths are conservative. The guarded exact-factor and draw entries
have no supplied potential parameter. -/
namespace DirectedFlowCutGap.RationalComputedPotential

open scoped BigOperators NNReal NNRat
open BinaryArithmetic
open BinaryFractionalWalkOracle (graph)
open RationalEdgeThresholds (Weights weights)
open ComputedPotential (coordinates)

variable {n : Nat}

private def denominator (w : Weights n) (e : Fin n × Fin n) : Nat :=
  value w[e.1.val][e.2.val].den

def period (w : Weights n) : Nat := ∏ e : Fin n × Fin n, denominator w e

theorem period_positive (w : Weights n) : 0 < period w := by
  apply Finset.prod_pos
  intro e _
  exact w[e.1.val][e.2.val].den_pos

theorem period_width (w : Weights n) :
    (period w).size ≤ (∑ e : Fin n × Fin n, w[e.1.val][e.2.val].den.length)+1 := by
  let bits := fun e : Fin n × Fin n => w[e.1.val][e.2.val].den.length
  have bound (S : Finset (Fin n × Fin n)) : (∏ e ∈ S, denominator w e) ≤ 2^(∑ e ∈ S, bits e) := by
    calc
      _ ≤ ∏ e ∈ S, 2^bits e := Finset.prod_le_prod fun e _ =>
        Nat.le_of_lt (value_lt w[e.1.val][e.2.val].den)
      _ = _ := (Finset.prod_pow_eq_pow_sum S bits 2)
  apply Nat.size_le.mpr
  exact (bound Finset.univ).trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

def scaled (w : Weights n) (e : Fin n × Fin n) : Nat :=
  (period w / denominator w e)*value w[e.1.val][e.2.val].num

private theorem scaled_cross (w : Weights n) (e : Fin n × Fin n) :
    denominator w e * scaled w e = period w * value w[e.1.val][e.2.val].num := by
  have divides : denominator w e ∣ period w :=
    Finset.dvd_prod_of_mem (denominator w) (Finset.mem_univ e)
  rw [scaled,← Nat.mul_assoc,Nat.mul_comm (denominator w e),Nat.div_mul_cancel divides]

theorem scaled_value (w : Weights n) (e : Fin n × Fin n) :
    (scaled w e : ℝ≥0) = (period w : ℝ≥0)*weights w e := by
  let f := w[e.1.val][e.2.val]
  have pos : (0 : ℝ≥0) < value f.den := by exact_mod_cast f.den_pos
  change (scaled w e : ℝ≥0) =
    (period w : ℝ≥0)*((((value f.num : ℚ≥0)/value f.den) : ℚ≥0) : ℝ≥0)
  rw [NNRat.cast_div,NNRat.cast_natCast,NNRat.cast_natCast,← mul_div_assoc,eq_div_iff pos.ne']
  rw [mul_comm (scaled w e : ℝ≥0)]
  exact_mod_cast scaled_cross w e

def potential (A : Vector (Vector Bool n) n) (w : Weights n) : Fin n → Nat :=
  let denominatorProduct := period w
  let scaledMatrix : Vector Nat (n*n) := Vector.ofFn fun i =>
    let edge := (finProdFinEquiv : Fin n × Fin n ≃ Fin (n*n)).symm i
    (denominatorProduct / denominator w edge)*value w[edge.1.val][edge.2.val].num
  coordinates A fun edge => scaledMatrix[(finProdFinEquiv edge).val]

theorem potential_value (A : Vector (Vector Bool n) n) (w : Weights n) :
    potential A w = coordinates A (scaled w) := by
  unfold potential
  apply congrArg (coordinates A)
  funext e
  simp only [Vector.getElem_ofFn,Fin.eta,Equiv.symm_apply_apply,scaled]

def Conservative (A : Vector (Vector Bool n) n) (w : Weights n) : Prop :=
  ∃ p : Fin n → ℝ, ∀ e ∈ graphEdges (graph A), (weights w e : ℝ) = p e.2-p e.1

def recognizes (A : Vector (Vector Bool n) n) (w : Weights n) : Bool :=
  PotentialBandCut.valid A w (potential A w) (period w)

theorem recognizes_sound {A : Vector (Vector Bool n) n} {w : Weights n}
    (passed : recognizes A w = true) : Conservative A w := by
  obtain ⟨positive,mono,exactLength⟩ := PotentialBandCut.valid_spec passed
  let p := potential A w
  refine ⟨fun v => (p v : ℝ)/(period w : ℝ),fun e actual => ?_⟩
  have hp : (period w : ℝ) ≠ 0 := by exact_mod_cast positive.ne'
  have value := congrArg (fun x : ℝ≥0 => (x : ℝ)) (exactLength e actual)
  have subtraction : ((p e.2-p e.1 : Nat) : ℝ) = (p e.2 : ℝ) - (p e.1 : ℝ) := by
    exact_mod_cast Nat.cast_sub (mono e actual)
  simp only [NNReal.coe_mul,NNReal.coe_natCast] at value
  rw [← sub_div,eq_div_iff hp, mul_comm, ← subtraction]
  exact value

private theorem integral_witness {A : Vector (Vector Bool n) n} {w : Weights n}
    (cons : Conservative A w) :
    ∃ p : Fin n → Int, ∀ e ∈ graphEdges (graph A), (scaled w e : Int) = p e.2-p e.1 := by
  obtain ⟨p,natLength⟩ := cons
  refine ⟨fun v => ⌊(period w : ℝ)*p v⌋,fun e actual => ?_⟩
  have ss := congrArg (fun x : ℝ≥0 => (x : ℝ)) (scaled_value w e)
  simp only [NNReal.coe_mul,NNReal.coe_natCast] at ss
  rw [natLength e actual] at ss
  have shifted : (period w : ℝ)*p e.2 = (period w : ℝ)*p e.1+((scaled w e : Int) : ℝ) := by
    simp only [Int.cast_natCast]
    rw [ss,mul_sub]
    ring
  dsimp only
  rw [shifted,Int.floor_add_intCast]
  omega

theorem recognizes_complete {A : Vector (Vector Bool n) n} {w : Weights n}
    (cons : Conservative A w) : recognizes A w = true := by
  obtain ⟨p,certificate⟩ := integral_witness cons
  unfold recognizes PotentialBandCut.valid
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨period_positive w,fun u _ v _ => ?_⟩
  change (!A[u.val][v.val] ||
    (decide (potential A w u ≤ potential A w v) &&
      decide (period w * value w[u.val][v.val].num =
        (potential A w v-potential A w u)*value w[u.val][v.val].den))) = true
  cases arc : A[u.val][v.val] with
  | false => simp
  | true =>
    have actual : (u,v) ∈ graphEdges (graph A) := (mem_graphEdges _ _).mpr arc
    have fixed := ComputedPotential.coordinates_preserve p certificate (u,v) actual
    have cross := (scaled_cross w (u,v)).symm
    rw [potential_value]
    simp only [Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨fixed.1,?_⟩
    rw [fixed.2,mul_comm (scaled w (u,v))]
    exact cross

theorem recognizes_iff (A : Vector (Vector Bool n) n) (w : Weights n) :
    recognizes A w = true ↔ Conservative A w :=
  ⟨recognizes_sound,recognizes_complete⟩

def exactFactor (A : Vector (Vector Bool n) n) (w : Weights n) : Option Nat :=
  PotentialBandCut.exactFactor A w (potential A w) (period w)

theorem exactFactor_spec {A : Vector (Vector Bool n) n} {w : Weights n} {k : Nat}
    (result : exactFactor A w = some k) :
    k = RationalInstanceEdgeFactor.least A w :=
  PotentialBandCut.exactFactor_spec result

theorem exactFactor_complete {A : Vector (Vector Bool n) n} {w : Weights n}
    (certified : Conservative A w) :
    exactFactor A w = some (RationalInstanceEdgeFactor.least A w) := by
  have passing := recognizes_complete certified
  change PotentialBandCut.valid A w (potential A w) (period w) = true at passing
  unfold exactFactor
  generalize result : PotentialBandCut.exactFactor A w (potential A w) (period w) = answer
  cases answer with
  | none => simp [PotentialBandCut.exactFactor,passing] at result
  | some k => rw [PotentialBandCut.exactFactor_spec result]

def family (A : Vector (Vector Bool n) n) (w : Weights n) :
    Option (List (Finset (Fin n × Fin n))) :=
  PotentialBandCut.checkedFamily A w (potential A w) (period w)

theorem family_complete {A : Vector (Vector Bool n) n} {w : Weights n}
    (certified : Conservative A w) : ∃ cuts, family A w = some cuts := by
  have passing := recognizes_complete certified
  change PotentialBandCut.valid A w (potential A w) (period w) = true at passing
  unfold family PotentialBandCut.checkedFamily
  rw [ite_eq_left passing]
  exact ⟨_,rfl⟩

theorem family_spec {A : Vector (Vector Bool n) n} {w : Weights n}
    {cuts : List (Finset (Fin n × Fin n))} (returned : family A w = some cuts) :
    0 < cuts.length ∧ cuts.length ≤ 2*(n+1) ∧
      (∀ X ∈ cuts, X ⊆ graphEdges (graph A) ∧ IsIntegralEdgeCut (graph A) X (edgeThresholdDemands (graph A) (weights w))) ∧
      ∀ e ∈ graphEdges (graph A),
        (cuts.countP (fun X => decide (e ∈ X)) : ℝ≥0) ≤ 2*(cuts.length : ℝ≥0)*weights w e :=
  PotentialBandCut.checkedFamily_spec returned

theorem family_original_factor {A : Vector (Vector Bool n) n} {w : Weights n}
    {cuts : List (Finset (Fin n × Fin n))} (returned : family A w = some cuts) (vertices : 4 ≤ n)
    (large : 1 < totalEdgeWeight (graph A) (weights w)) :
    ∀ e ∈ graphEdges (graph A), (cuts.countP (fun X => decide (e ∈ X)) : ℝ≥0) ≤
      (cuts.length : ℝ≥0)*(ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ≥0)*weights w e :=
  PotentialBandCut.checkedFamily_original_factor returned vertices large

def draw (A : Vector (Vector Bool n) n) (w : Weights n) (tape : Bits) : Option (PotentialBandCut.Result n) :=
  PotentialBandCut.checkedDraw A w (potential A w) (period w) tape

theorem draw_enough {A : Vector (Vector Bool n) n} {w : Weights n}
    (certified : Conservative A w) (tape : Bits)
    (enough : DefaultFamilySampler.tapeBudget (period w) ≤ tape.length) :
    ∃ X defaulted used, draw A w tape = some ((X,defaulted),(tape.drop used,used)) ∧
      used ≤ DefaultFamilySampler.tapeBudget (period w) ∧ X ⊆ graphEdges (graph A) ∧
      IsIntegralEdgeCut (graph A) X (edgeThresholdDemands (graph A) (weights w)) := by
  have passing := recognizes_complete certified
  unfold draw
  rw [PotentialBandCut.checkedDraw_value passing]
  exact PotentialBandCut.draw_enough (period_positive w) passing tape enough

theorem draw_fair_original_factor {A : Vector (Vector Bool n) n} {w : Weights n}
    (certified : Conservative A w) (vertices : 4 ≤ n)
    (large : 1 < totalEdgeWeight (graph A) (weights w))
    (e : Fin n × Fin n) (actual : e ∈ graphEdges (graph A)) :
    FiniteAmplification.probability ((EncodedSolverBits.fairTape
      (DefaultFamilySampler.tapeBudget (period w))).map
      (fun tape => (draw A w tape).map (fun reached => reached.1.1)))
      (fun out => out.elim False (fun X => e ∈ X)) ≤
      (ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ)*weights w e :=
  PotentialBandCut.checkedDraw_fairTape_original_factor (recognizes_complete certified) vertices large e actual

end DirectedFlowCutGap.RationalComputedPotential
