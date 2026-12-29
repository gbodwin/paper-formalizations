import SelectorRunMain

open GraphRegularity GraphRegularity.PositiveSelector GraphRegularity.Cost
open NotesBridge
namespace SelectorRun
variable {n b s : ℕ}

def width (n b s w : ℕ) :=
  (b+2*w+1) + (2*s+1) + (2*LP.scoreBits n b w+1) + n*(n*(b+1)+1)

def atom (A : QMat n) (C : Pair n) (i j : Fin n) :=
  if inside C (i,j) then A (i,j) else 0

/-- For a given candidate all rational score data fit one common budget.
The first two clauses cover *arbitrary* partial sums at both loop depths. -/
def ScoreData (A : QMat n) (d : Fin n → ℕ) (C : Pair n) (u : ℕ) :=
  let x := Search.num A C
  (∀ i (J : Finset (Fin n)), Bits u ((∑ j ∈ J, atom A C i j:ℚ):ℝ)) ∧
  (∀ I : Finset (Fin n), Bits u ((∑ i ∈ I, ∑ j, atom A C i j:ℚ):ℝ)) ∧
  (∀ S, Bits u (volN d S:ℝ)) ∧
  Bits u (Search.den (costsQ d) C:ℝ) ∧
  Bits u (x:ℝ) ∧ Bits u (|x|:ℚ) ∧ Bits u ((x*|x|:ℚ):ℝ) ∧
  Bits u (Search.key (Search.num A) (costsQ d) C:ℝ) ∧
  ∀ D, Bits u ((Search.key (Search.num A) (costsQ d) C -
    Search.key (Search.num A) (costsQ d) D:ℚ):ℝ)

theorem score_width {A : QMat n} (ha : LP.Input A b) (s : ℕ)
    (d : Fin n → ℕ) (C : Pair n) : ScoreData A d C (width n b s (W d)) := by
  have inner (i : Fin n) (J : Finset (Fin n)) :
      Bits (n*(b+1)) ((∑ j ∈ J, atom A C i j:ℚ):ℝ) := by
    simpa only [Fintype.card_fin] using
      (LP.partial_sum (f := atom A C i) (b := b) (fun j => by
        unfold atom
        split
        · exact ha _
        · simpa using (Bits.zero (b := b))) J)
  have outer (I : Finset (Fin n)) :
      Bits (n*(n*(b+1)+1)) ((∑ i ∈ I, ∑ j, atom A C i j:ℚ):ℝ) := by
    simpa only [Fintype.card_fin] using (LP.partial_sum
      (f := fun i => ∑ j, atom A C i j) (fun i => inner i Finset.univ) I)
  have h := LP.numerator ha C
  have le : n*(b+1) ≤ n*(n*(b+1)+1) := by
    by_cases hn : n = 0
    · simp [hn]
    exact Nat.mul_le_mul_left n ((Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hn)).trans
      (Nat.le_add_right _ _))
  simp only [ScoreData,Rat.cast_abs,Rat.cast_mul]
  refine ⟨fun i J => (inner i J).mono ?_,fun I => (outer I).mono ?_,
    fun S => (Bits.nat (vol_bound d S)).mono ?_,(LP.denominator d C).mono ?_,
    h.mono ?_,h.abs.mono ?_,(h.mul h.abs).mono ?_,(LP.key_bits ha d C).mono ?_,
    fun D => (LP.comparison_bits ha d C D).mono ?_⟩
  all_goals unfold width LP.scoreBits; omega

/-- Every LP entry and every returned coordinate is accounted for, even on
an infeasible branch that returns arbitrary rational data. The output-size
premise must therefore apply to *all* replies. -/
def BranchData (A : QMat n) (d : Fin n → ℕ) (L : LP.Optimizer n)
    (g : Guess n) (u : ℕ) :=
  (LP.program A d g).fits u ∧
  ∀ P, LP.adapter L A d g = some P →
    (∀ k, Bits u (LP.read P k:ℝ)) ∧
    (∀ t ∈ rawLevels P, Bits u (t:ℝ)) ∧
    ∀ t ∈ rawLevels P, ∀ r ∈ rawLevels P, Bits u ((t-r:ℚ):ℝ)

theorem branch_width {A : QMat n} {d : Fin n → ℕ} {L : LP.Optimizer n}
    (ha : LP.Input A b) (hs : LP.OutputBound L (b+2*W d+1) s)
    {g : Guess n} (hg : g ∈ requests d) :
    BranchData A d L g (width n b s (W d)) := by
  obtain ⟨f,r,o⟩ := LP.fits ha hg
  have a : b+2*W d+1 ≤ width n b s (W d) := by unfold width; omega
  have l : s ≤ width n b s (W d) := by unfold width; omega
  refine ⟨⟨fun i j => (f i j).mono a, fun i => (r i).mono a, fun i => (o i).mono a⟩,?_⟩
  intro P e
  have h := LP.output_size ha hs g hg P e
  have z := LP.threshold_bits h
  refine ⟨fun k => (h k).mono l,fun t ht => (z t ht).mono l,?_⟩
  intro t ht u hu
  rw [Rat.cast_sub]
  exact ((z t ht).sub (z u hu)).mono (by unfold width; omega)

theorem width_ok {A : QMat n} {d : Fin n → ℕ} {L : LP.Optimizer n}
    (ha : LP.Input A b) (hs : LP.OutputBound L (b+2*W d+1) s) :
    let u := width n b s (W d)
    (∀ g ∈ requests d, BranchData A d L g u) ∧ (∀ C, ScoreData A d C u) ∧
    (∀ i, Bits u (A i:ℝ)) ∧ (∀ i, Bits u (d i:ℝ)) := by
  intro u
  refine ⟨fun _ hg => branch_width ha hs hg,score_width ha _ _,
    fun i => (ha i).mono (by unfold u width; omega),fun i => ?_⟩
  have hi : d i ≤ W d :=
    Finset.single_le_sum (f := d) (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
  exact Bits.nat (by unfold u width; omega)

end SelectorRun
